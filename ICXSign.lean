import ICXBase
import ICXClip
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

/-- Only the signs at actual contacts are assumed. The approximant has
the required sign at every dual point of the affine hyperplane. -/
theorem approx_contact (hi : Integrable F (σ n)) (hf : Factored K F)
    (hs : ∀ᵐ ω ∂σ n, nu K 0 ω p = 1 → 0 ≤ F ω) (he : 0<ε) :
    ∃ D : Dual n → ℝ, Continuous D ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
      Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      (∫ ω, |F ω - D (nu K 0 ω)| ∂σ n) < ε := by
  obtain ⟨D,hD,hd,ha⟩ := approx hi hf (half_pos he)
  obtain ⟨m,hm⟩ := ((barrier_cost_limit hi hs).eventually_lt_const (half_pos he)).exists
  let E := fun l => max (D l) (barrier p m l)
  have hE := clipped_int hd p m
  refine ⟨E,hD.max (barrier_cont p m),?_,hE,?_⟩
  · intro l hl
    exact (show 0 ≤ barrier p m l by simp [barrier,hl]).trans (le_max_right _ _)
  have hb := barrier_cost_int hi p K m
  refine lt_of_le_of_lt (integral_mono_ae (hi.sub hE).abs ((hi.sub hd).abs.add hb) ?_) ?_
  · exact Eventually.of_forall fun _ => clip_bound _ _ _
  erw [integral_add (hi.sub hd).abs hb]
  exact (add_lt_add ha hm).trans_eq (add_halves ε)

theorem approx_mask (hk : PR.Solid K) (hz : 0∈interior K)
    (hi : Integrable F (σ n)) (hf : Factored K F)
    (hs : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), 0 ≤ F ω) (he : 0<ε) :
    ∃ D : Dual n → ℝ, Continuous D ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
      Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      (∫ ω, |F ω - D (nu K 0 ω)| ∂σ n) < ε := by
  apply approx_contact hi hf _ he
  filter_upwards [(ae_restrict_iff' (mask_compact hz hk p).measurableSet).mp hs,
    mask_ae hk hz] with ω hω hm
  exact fun h => hω ((hm p).mp h)

end Planar.ICX
