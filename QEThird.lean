import QELaw
import QEVariance
import QEPush
import QLCentered

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem limit_moments (u v : ℝ) :
    QP.Moments (limitLaw u v) (fun x => x) (v^2/18+u^2) (-(v^3)/135) := by
  have h := push_moments ((scale_moments QL.center_latent v).prod
    (scale_moments normal_moments u))
  rw [show v^2*(1/18)+u^2*1 = v^2/18+u^2 by ring,
    show v^3*(-1/135)+u^3*0 = -(v^3)/135 by ring] at h
  exact h

/-- The limit cannot be any affine Gaussian image, including a point mass. -/
theorem limit_nongaussian (u : ℝ) (hv : 0 < v) (m s : ℝ) :
    limitLaw u v ≠ normal.map (fun x => m+s*x) := by
  intro he
  have hm := (limit_moments u v).mean
  have ht := (limit_moments u v).third
  have hi : Measurable (fun x : ℝ => x) := measurable_id
  rw [he,integral_map (by fun_prop) hi.aestronglyMeasurable,
    integral_add (integrable_const m) (normal_moments.one.const_mul s),
    integral_const_mul,normal_moments.mean,integral_const,measureReal_univ_eq_one,one_smul,
    mul_zero,add_zero] at hm
  subst m
  simp only [zero_add] at he
  rw [he,integral_map (by fun_prop) (hi.pow_const (3:ℕ)).aestronglyMeasurable] at ht
  simp only [mul_pow,integral_const_mul,normal_third,mul_zero] at ht
  have hpos : 0 < v^3 := by positivity
  linarith only [ht,hpos]

end Planar.QE
