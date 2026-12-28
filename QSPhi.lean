import QFCdf
import TGInequality
import TZSlope

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


open QC

theorem Phi_cont : Continuous Phi := TG.H_continuous.div_const _

theorem Phi_inc : StrictMono Phi := by
  intro x y h
  obtain ⟨z,_,hz⟩ := TZ.mvt h.le (fun x _ => TG.H_deriv x)
  exact div_lt_div_of_pos_right (sub_pos.mp (hz.symm ▸
    mul_pos (TG.G_pos z) (sub_pos.mpr h) : 0 < TG.H y - TG.H x)) TG.K_pos

theorem Phi_lip (h : x ≤ y) : Phi y - Phi x ≤ (y-x)/TG.K := by
  unfold Phi
  obtain ⟨z,_,hz⟩ := TZ.mvt h (fun x _ => TG.H_deriv x)
  rw [← sub_div,hz]
  refine div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sub_nonneg.mpr h) ?_) TG.K_pos.le
  rw [TG.G,Real.exp_le_one_iff]
  nlinarith [sq_nonneg z]

theorem gaussian_bound (x : ℝ) : x * TG.G x ≤ 1 := by
  rw [TG.G,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  nlinarith [sq_nonneg (x-1),Real.add_one_le_exp (x^2/2)]

theorem pos_scale (ha : 1/2 ≤ a) (hb : a ≤ 1) (ht : 0 ≤ t) :
    |Phi (a*t) - Phi t| ≤ (2/TG.K)*(1-a^2) := by
  have h := mul_le_of_le_one_left ht hb
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Phi_inc.monotone h))]
  obtain ⟨z,hz,he⟩ := TZ.mvt h (fun x _ => TG.H_deriv x)
  unfold Phi
  rw [← sub_div,he,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ TG.K_pos.le
  have h' : t*TG.G z ≤ 2 := by
    have ht' : t ≤ 2*z := by nlinarith [hz.1]
    nlinarith only [mul_le_mul_of_nonneg_right ht' (TG.G_pos z).le,gaussian_bound z]
  nlinarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hb),
    mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hb)]

end Planar.QS
