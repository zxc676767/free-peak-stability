import IACRecovery
import IACRadial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}
variable {R : ℝ} {g : Space n → ℝ}

variable {B : Dual n → ℝ} {E : Dir n → ℝ} {J : ℕ → Set (Space n)}

theorem capture {r : ℝ} (hk : PR.Solid K)
    (hs : ∀ᶠ j in atTop, PR.Solid (S j)) (hS : Near K S)
    (hr : closedBall 0 r ⊆ interior K) :
    ∀ᶠ j in atTop, closedBall 0 r ⊆ S j := by
  let S' := fun j => if PR.Solid (S j) then S j else K
  have hs' : ∀ j, PR.Solid (S' j) := by
    intro j
    unfold S'
    split
    · assumption
    exact hk
  have he : ∀ᶠ j in atTop, S' j=S j := hs.mono fun j hj => if_pos hj
  have hS' : Near K S' := by
    refine Tendsto.congr' ?_ hS
    filter_upwards [he] with j hj
    rw [hj]
  filter_upwards [MD.inside hk.compact hk.nonempty hs' hS' (isCompact_closedBall _ _) hr,he]
    with j hj he'
  rw [←he']
  exact hj.trans interior_subset

theorem radial_recovery {r : ℝ} [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K) (hr : 0<r) (hr' : closedBall 0 r ⊆ interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : Integrable F (σ n)) (he : MemLp E 2 (σ n)) (he₀ : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω+E ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0))
    (hb : Continuous B) (hnB : ∀ p, B p≤0)
    (hgc : Continuous g) (hg : ∀ y, 0≤g y) (hg' : ConvexOn ℝ univ g) (h₀ : g 0=0) :
    let U := fun j => recover (S j) (Z j) (d j) D B g
    (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
    Near K U ∧
    ∀ e>0, ∀ᶠ j in atTop, (∫ ω, radial_price K (S j) (U j) (d j)
      (field K D+spatial_field K x B g) ω ∂σ n) <
      (n:ℝ)/r^(n-1)*(∫ ω, power K ω*E ω ∂σ n)+e := by
  obtain ⟨hu,hT,hp,h₁,_⟩ := first_step hn hk hi hs hS hd ht hx hZ hc
  obtain ⟨hw,hn',h₂,_⟩ := spatial_result hn hk hi
    (hu.mono fun _ hj => hj.2.2.1) hp hd ht hZ (hu.mono fun _ hj => hj.2.2.2)
    hb hnB hgc hg hg' h₀
  refine ⟨hw,hn',fun e he' => ?_⟩
  have hlim := h₁.add h₂
  rw [add_zero] at hlim
  have hn₀ : 0<(n:ℝ)/r^(n-1) := by positivity
  have ha := contact_budget hn hk hi hs hS hd ht hx hZ hc hf he he₀ hsign hv
    (e/2/((n:ℝ)/r^(n-1))) (by positivity)
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  have hcap := capture hk (hu.mono fun _ hj => hj.1) hT hr'
  filter_upwards [hu,hw,hss,hcap,hlim.eventually_lt_const (half_pos he'),ha]
    with j hu' hw' hj hcap' hlim' ha'
  refine (radial_join_bound hn hk hi (hs j) hj.1 hu'.1 hu'.2.1 hw'.1 hw'.2.1 (hd j)
    (field_square hk hi hc) (spatial_square hk hi x hb hgc) (Z j) hr hcap').trans_lt ?_
  have h₃ := mul_lt_mul_of_pos_left ha' hn₀
  rw [mul_add,mul_div_cancel₀ _ hn₀.ne'] at h₃
  unfold radial_price
  linarith only [hlim',h₃]

end Planar.IAC
