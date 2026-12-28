import MAResult
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension

/-- Distributional derivative of a column of a Lipschitz vector field.
The test function may have arbitrary compact support. -/
theorem integration_parts {n : ℕ} {F : Space n → Space n} {L : ℝ≥0}
    (hF : LipschitzWith L F) {φ : Space n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (u a : Space n) :
    (∫ x, ⟪fderiv ℝ F x u,a⟫ * φ x) = -(∫ x, ⟪F x,a⟫ * fderiv ℝ φ x u) := by
  let p : Space n →L[ℝ] ℝ := innerSL ℝ a
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hφ le_rfl
  have he := LipschitzWith.integral_lineDeriv_mul_eq (μ:=volume) (p.lipschitz.comp hF) hC hk u
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hF.ae_differentiableAt (μ:=volume)] with x hx
    have h := (p.hasFDerivAt.comp x hx.hasFDerivAt).hasLineDerivAt u
    rw [h.lineDeriv,ContinuousLinearMap.comp_apply]
    exact congrArg (fun t => t * φ x) (real_inner_comm a (fderiv ℝ F x u))
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [((hφ.differentiable le_rfl x).lineDeriv_eq_fderiv),map_neg,neg_mul,
    Function.comp_apply,mul_comm]
  exact congrArg (fun t => -(t * fderiv ℝ φ x u)) (real_inner_comm (F x) a)

end Planar.LV
