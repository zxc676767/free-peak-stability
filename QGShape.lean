import TSTail
import BLRealize

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem center_eq (n : ℕ) : TS.center n 0 = n := by simp [TS.center,BP.time,TA.scale]

theorem tau_eq (n : ℕ) : TA.tau n 0 = Real.sqrt (n:ℝ) := by simp [TA.tau,TA.scale]

theorem param_eq (hn : 0 < n) : TS.shape n 0 = TZ.E 0 (1/Real.sqrt (n:ℝ)) := by
  have h := TS.param hn (s:=0) (by simp)
  rw [TS.shape,tau_eq,zero_mul]
  simp only [zero_mul,zero_add,tau_eq,← one_div] at h
  rw [h]

theorem reference_eq (_hn : 0 < n) : TS.mean0 n 0 = (n:ℝ)+1 := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have h := CX.p_mean (Center.W_measurable n 0) (Ref.W_integrable hs)
  rw [Ref.W_mean hs,BL.mu_log] at h
  unfold TS.mean0 TF.referenceMean
  rw [MT.weighted (fun t => BP.time 0 t*TF.T (BP.interval 0) n (MT.weight 0) t),← h,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [CX.ae_ne_real 0] with y hy
  rcases lt_or_gt_of_ne hy with h'|h'
  · rw [indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from not_lt.mpr h'.le),
      CX.p_zero (Ref.W_nonneg hs) h',zero_mul]
  rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from h'),BP.time_T,TL.T_eq hs,ND.reference_density hs h']
  ring

theorem shape_mean (hn : 0 < n) :
    TS.height n 0 * (∫ x, x*TS.shape n 0 x) = 1 / Real.sqrt (n:ℝ) := by
  rw [← TS.first hn (by simp),TS.shift,tau_eq,center_eq]
  change (TS.mean0 n 0 - n) / _ = _
  rw [reference_eq hn,add_sub_cancel_left]

end Planar.QG
