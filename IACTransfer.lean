import IACRemainder
import IACUniform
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

variable {E : Dir n → ℝ}

/-- A displacement meeting an L¹ obstacle up to E on the contact directions
has asymptotically zero violation after adding E. -/
theorem transfer [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : Integrable F (σ n)) (he : Integrable E (σ n)) (he' : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω+E ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (field (S j) D+E) ω ∂σ n)
      atTop (𝓝 0) := by
  obtain ⟨A,ha,hb⟩ := eventual_control hk hi hs hS ht hc
  have hr := remainder_limit hk hi hs hS hd ht hx hZ ha hc
    (hb.mono fun j hj => ⟨hj.1,hj.2.2⟩) hf he he' hsign
  have hl := hv.add hr
  rw [add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _) ?_
  filter_upwards [hb] with j hj
  have hv₁ := obstacle_integrable (hs j) hj.1 hf (Z j) (d j)
  have hr₁ := remainder_int (hs j) hj.1 hf he hc hj.2.2 (Z j) (d j)
  have hf₁ := ((field_integrable (hs j) hj.1 hc hj.2.2).1.integrable (by norm_num)).add he
  rw [←integral_add hv₁ hr₁]
  refine integral_mono (obstacle_integrable (hs j) hj.1 hf₁ _ _) (hv₁.add hr₁) (fun ω => ?_)
  simp only [Pi.add_apply,violation,remainder]
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  generalize (nu (S j) 0 ω (Z j)-1)/d j=b
  linarith only [le_max_left (b-field (S j) D ω) 0,
    le_max_left (max (b-field (S j) D ω) 0 - max (b-F ω) 0 - E ω) 0]

theorem obstacle_fit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : Integrable F (σ n))
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0)) :
    Tendsto (fun j => volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j) atTop (𝓝 0) := by
  apply cut_limit hn hk hi hs hS hd ht hx hZ hc
  simpa only [add_zero] using transfer (E:=0) hk hi hs hS hd ht hx hZ hc hf
    (integrable_zero _ _ _) (Eventually.of_forall fun _ => le_rfl)
    (by simpa only [Pi.zero_apply,add_zero] using hsign) hv

end Planar.IAC
