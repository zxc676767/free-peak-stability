import IACContinuous
import IACRaw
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

/-- Both first variations on a single marked sequence for exact contact data. -/
theorem exact_recovery [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hf : Integrable F (σ n))
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω ≤ field K D ω)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n)
      atTop (𝓝 0))
    (hb : Continuous B) (hnB : ∀ p, B p≤0)
    (hgc : Continuous g) (hg : ∀ y, 0≤g y) (hg' : ConvexOn ℝ univ g) (h₀ : g 0=0) :
    let U := fun j => recover (S j) (Z j) (d j) D B g
    (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
    Near K U ∧
    Tendsto (fun j => ∫ ω, radial_price K (S j) (U j) (d j)
      (field K D+spatial_field K x B g) ω ∂σ n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ ω, price K (S j) (U j) (d j)
      (field K D+spatial_field K x B g) ω ∂σ n) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hi)
  have he : MemLp (0 : Dir n → ℝ) 2 (σ n) := MemLp.zero
  have he' : ∀ᵐ ω ∂σ n, 0≤(0 : Dir n → ℝ) ω := Eventually.of_forall fun _ => le_rfl
  have h' : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → F ω≤field K D ω+(0 : Dir n → ℝ) ω := by
    simpa only [Pi.zero_apply,add_zero] using hsign
  obtain ⟨hu,hU,h₁⟩ := radial_recovery hn hk hi hr hr' hs hS hd ht hx hZ hc
    hf he he' h' hv hb hnB hgc hg hg' h₀
  obtain ⟨_,_,h₂⟩ := recovery hn hk hi hs hS hd ht hx hZ hc
    hf he he' h' hv hb hnB hgc hg hg' h₀
  refine ⟨hu,hU,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun e he₁ => ?_
    filter_upwards [h₁ e he₁] with j hj
    unfold radial_price at hj ⊢
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    simpa only [Pi.zero_apply,mul_zero,integral_zero,zero_add] using hj
  refine Metric.tendsto_nhds.mpr fun e he₂ => ?_
  filter_upwards [h₂ e he₂] with j hj
  unfold price at hj ⊢
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  simpa only [Pi.zero_apply,mul_zero,integral_zero,zero_add] using hj

end Planar.IAC
