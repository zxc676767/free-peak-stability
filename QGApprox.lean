import QGL1
import QFCdf

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem set_error (hn : 0 < n) (A : Set ℝ) :
    |TS.height n 0 * (∫ x in A, TS.shape n 0 x) -
      TS.height n 0 * (∫ x in A, TG.G x)| ≤ err n := by
  rw [← mul_sub,← integral_sub (shape_int hn).integrableOn TG.G_int.integrableOn,
    abs_mul,abs_of_pos (height_pos hn)]
  apply le_trans _ (l1_error hn)
  apply mul_le_mul_of_nonneg_left _ (height_pos hn).le
  exact (abs_integral_le_integral_abs).trans
    (setIntegral_le_integral ((shape_int hn).sub TG.G_int).abs
      (Eventually.of_forall fun x => abs_nonneg _))

theorem head_error (hn : 0 < n) (t : ℝ) :
    |TS.height n 0 * (∫ x in Iic t, TS.shape n 0 x) - QC.Phi t| ≤ 2 * err n := by
  have h := set_error hn univ
  rw [setIntegral_univ,setIntegral_univ,shape_total hn,abs_sub_comm] at h
  change |TS.height n 0 * TG.K - 1| ≤ _ at h
  rw [two_mul]
  refine (abs_sub_le _ (TS.height n 0 * TG.H t) _).trans (add_le_add (set_error hn (Iic t)) ?_)
  have he : TS.height n 0 * TG.H t - QC.Phi t =
      (TS.height n 0 * TG.K - 1) * QC.Phi t := by
    unfold QC.Phi
    field_simp [TG.K_pos.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (QC.Phi_bounds t).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (QC.Phi_bounds t).2).trans h

end Planar.QG
