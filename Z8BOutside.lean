import Z8BParameters
import JHCdf
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem z_square (ha : 0 < a) : atom a * z a ^ 2 ≤ 1 - atom a := by
  have hv := vv_pos ha
  rw [z,div_pow,Real.sq_sqrt hv.le,←mul_div_assoc,div_le_iff₀ hv]
  linarith only [gap_identity a,mul_pos (atom_pos a) (even_pos ha)]

theorem K_low : 5/2 < K := by
  rw [K_eq]
  exact Real.lt_sqrt_of_sq_lt (by linarith only [Real.pi_gt_d2])

theorem score_le (a : ℝ) : score a ≤ atom a - 1/2 + z a / K := by
  have h := QS.Phi_lip (x:=-z a) (y:=0) (neg_nonpos.mpr (z_nn _))
  rw [JH.Phi_zero,zero_sub,neg_neg] at h
  rw [score_eq]
  linarith only [h]

theorem score_small (ha : 0 < a) (hb : a ≤ 1/10000) : score a < 0.53 := by
  have he : 0.9999 ≤ atom a := by
    rw [atom]
    linarith only [Real.add_one_le_exp (-a),hb]
  have hz : z a < 1/50 := by
    have hm := mul_le_mul_of_nonneg_right he (sq_nonneg (z a))
    nlinarith only [hm,z_square ha,he,z_nn a]
  have hp : atom a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  have hd : z a / K < 1/50 := by
    rw [div_lt_iff₀ K_pos]
    linarith only [K_low,hz]
  linarith only [score_le a,hp,hd]

theorem score_large (ha : 1/4 ≤ a) : score a ≤ 1/2 := by
  have ha' : 0 < a := by linarith only [ha]
  by_cases hp : atom a ≤ 1/2
  · rw [score_eq]
    exact (sub_le_self _ (Phi_bounds _).1).trans hp
  have hl := (lt_of_not_ge hp).le
  have hu : atom a ≤ 4/5 := by
    rw [atom,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp a,ha]
  have pp : 4/25 ≤ atom a * (1-atom a) := by
    linarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hz : z a ≤ 5/2*(1-atom a) := by
    have he := mul_le_mul_of_nonneg_right pp (by linarith only [hu] : 0 ≤ 1-atom a)
    have hm : (z a)^2 ≤ (5/2*(1-atom a))^2 := by
      apply le_of_mul_le_mul_left _ (atom_pos a)
      linarith only [he,z_square ha']
    exact le_of_sq_le_sq hm (by linarith only [hu])
  have hd : z a / K ≤ 1-atom a := by
    rw [div_le_iff₀ K_pos]
    apply hz.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left K_low.le (by linarith only [hu])
  linarith only [score_le a,hd]

end Planar.Z8B
