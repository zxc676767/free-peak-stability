import JHHalfMoments
import JHThird
import QEPush

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.JH
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem limit_moments (u v : ℝ) :
    QP.Moments (limitLaw u v) (fun x => x) (v^2*(1-2/Real.pi)+u^2) (v^3*(-α*(4/Real.pi-1))) := by
  have h := QE.push_moments ((QE.scale_moments half_moments v).prod
    (QE.scale_moments QE.normal_moments u))
  rw [mul_one,mul_zero,add_zero] at h
  exact h

/-- The limit cannot be any affine Gaussian image, including a point mass. -/
theorem limit_nongaussian (u : ℝ) (hv : 0 < v) (m s : ℝ) :
    limitLaw u v ≠ QE.normal.map (fun x => m+s*x) := by
  intro he
  have hm := (limit_moments u v).mean
  have ht := (limit_moments u v).third
  have hi : Measurable (fun x : ℝ => x) := measurable_id
  rw [he,integral_map (by fun_prop) hi.aestronglyMeasurable,
    integral_add (integrable_const m) (QE.normal_moments.one.const_mul s),
    integral_const_mul,QE.normal_moments.mean,integral_const,measureReal_univ_eq_one,one_smul,
    mul_zero,add_zero] at hm
  subst m
  simp only [zero_add] at he
  rw [he,integral_map (by fun_prop) (hi.pow_const (3:ℕ)).aestronglyMeasurable] at ht
  simp only [mul_pow,integral_const_mul,QE.normal_third,mul_zero] at ht
  have hpos : 0 < v^3 := by positivity
  exact (mul_neg_of_pos_of_neg hpos third_limit_neg).ne ht.symm

end Planar.JH
