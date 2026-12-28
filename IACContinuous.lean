import IACChange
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

theorem continuous_fit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : MemLp F 2 (σ n))
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → 0≤field K D ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0))
    (hb : Continuous B) (hnB : ∀ p, B p≤0)
    (hgc : Continuous g) (hg : ∀ y, 0≤g y) (hg' : ConvexOn ℝ univ g) (h₀ : g 0=0)
    (happrox : ∀ ε>0, ∃ W : Dual n → ℝ, Continuous W ∧
      (∫ ω, power K ω*|F ω-field K W ω| ∂σ n)<ε) :
    ∀ e>0, ∀ᶠ j in atTop, ∃ U, PR.Solid U ∧ 0∈interior U ∧ Z j∈U ∧
      hausdorffDist K U<e ∧
      (∫ ω, price K (S j) U (d j) (F+field K D+spatial_field K x B g) ω ∂σ n)<e := by
  intro e he
  have hn' : 0<(n:ℝ) := by positivity
  obtain ⟨W,hW,hW'⟩ := happrox (e/4/(n:ℝ)) (by positivity)
  let E := fun ω => |F ω-field K W ω|
  have he' : MemLp E 2 (σ n) := by
    simpa only [E,Real.norm_eq_abs,Pi.sub_apply] using (hf.sub (field_square hk hi hW)).norm
  have hc' : Continuous (W+D) := hW.add hc
  have hsign' : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω≤field K (W+D) ω+E ω := by
    filter_upwards [hsign] with ω hω
    intro hx'
    change F ω≤field K W ω+field K D ω+|F ω-field K W ω|
    linarith only [hω hx',le_abs_self (F ω-field K W ω)]
  obtain ⟨hu,hU,hu'⟩ := recovery hn hk hi hs hS hd ht hx hZ hc'
    (hf.integrable (by norm_num)) he' (Eventually.of_forall fun _ => abs_nonneg _)
    hsign' hv hb hnB hgc hg hg' h₀
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  filter_upwards [hu,Tendsto.eventually_lt_const he hU,hu' (e/2) (half_pos he),hss]
    with j hj hj' hu₁ hsj
  refine ⟨_,hj.1,hj.2.1,hj.2.2,hj',?_⟩
  have hB := spatial_square hk hi x hb hgc
  have hF := (hf.add (field_square hk hi hc)).add hB
  have hG := (field_square hk hi hc').add hB
  have h₁ := price_change hn hk hi (hs j) hsj.1 hj.1 hj.2.1 (d j) hF hG
  have heq : (∫ ω, power K ω*|(F+field K D+spatial_field K x B g) ω-
      (field K (W+D)+spatial_field K x B g) ω| ∂σ n) =
      (∫ ω, power K ω*E ω ∂σ n) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Pi.add_apply,field,E,add_sub_add_right_eq_sub]
  rw [heq] at h₁
  have h₂ := (lt_div_iff₀' hn').mp hW'
  change (n:ℝ)*(∫ ω, power K ω*E ω ∂σ n)<e/4 at h₂
  linarith only [h₁,h₂,hu₁]

end Planar.IAC
