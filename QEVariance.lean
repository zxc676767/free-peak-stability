import QENormal
import QPMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem normal_second : (∫ x, x^2 ∂normal) = 1 := by
  have hi : Integrable (fun x => x^2 * TG.G x) := by
    rw [TG.G_eq]
    simpa using integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (-1:ℝ)<(2:ℕ))
  have hd (x : ℝ) : HasDerivAt (fun y => y*TG.G y) (TG.G x-x^2*TG.G x) x := by
    convert (hasDerivAt_id' x).mul (TG.G_deriv x) using 1
    ring
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hd (TG.G_int.sub hi) TG.G_first
  rw [integral_sub TG.G_int hi] at he
  rw [normal_int,← sub_eq_zero.mp he]
  exact div_self TG.K_pos.ne'

theorem normal_third : (∫ x, x^3 ∂normal) = 0 := by
  have h := integral_neg_eq_self (fun x => x^3 * TG.G x) volume
  simp only [TG.G_neg,show ∀ x : ℝ, (-x)^3 = -(x^3) by intro x; ring,neg_mul,integral_neg] at h
  rw [normal_int]
  have he : (∫ x, x^3*TG.G x) = 0 := by linarith only [h]
  rw [he,zero_div]

theorem normal_moments : QP.Moments normal (fun x => x) 1 0 := by
  refine ⟨measurable_id,?_,normal_pow_int 2,normal_pow_int 3,?_,normal_second,normal_third⟩
  · simpa using normal_pow_int 1
  rw [normal_int,TG.mean_zero,zero_div]

end Planar.QE
