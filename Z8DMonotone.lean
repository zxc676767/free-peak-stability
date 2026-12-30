import Z8DNegative
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


theorem log_slope {x : ℝ} (hx : 0 < x) (hp : p < 1) (he : x ≤ p) :
    -Real.log (1-x)/x ≤ -Real.log (1-p)/p := by
  rcases he.eq_or_lt with h|h
  · rw [h]
  have hq := sub_pos.mpr hp
  have hr := sub_pos.mpr (h.trans hp)
  have hm := strictConcaveOn_log_Ioi.secant_strict_mono (zero_lt_one' ℝ) hq hr
    (show 1-p ≠ 1 by linarith) (show 1-x ≠ 1 by linarith) (by linarith)
  rw [Real.log_one,sub_zero,sub_zero,show 1-p-1 = -p by ring,
    show 1-x-1 = -x by ring,div_neg_eq_neg_div,div_neg_eq_neg_div,
    ←neg_div,←neg_div] at hm
  exact hm.le

theorem log_order {x T : ℝ} (hx : 0 < x) (hp : p < 1) (he : x ≤ p)
    (ht : x ≤ T) (hl : T ≤ -Real.log (1-x)) :
    0 ≤ (T-x)/x ∧ (T-x)/x ≤ (-Real.log (1-p)-p)/p := by
  have hp' := hx.trans_le he
  refine ⟨div_nonneg (sub_nonneg.mpr ht) hx.le,?_⟩
  rw [sub_div,sub_div,div_self hp'.ne',div_self hx.ne']
  exact sub_le_sub ((div_le_div_of_nonneg_right hl hx.le).trans (log_slope hx hp he)) le_rfl

theorem denom_mono {x T l : ℝ} (hx : 0 < x) (hp : p < 1) (he : x ≤ p)
    (ht : x ≤ T) (hl : T ≤ -Real.log (1-x)) (hm : 0 ≤ m) (hi : 0 ≤ l) :
    (T-x)/(1-x) ≤ (-Real.log (1-p)-p)/(1-p) ∧
    denom x (1-x) m ((T-x)/(1-x)) l ≤
      denom p (1-p) m ((-Real.log (1-p)-p)/(1-p)) l := by
  have hq := sub_pos.mpr hp
  have hr := sub_pos.mpr (he.trans_lt hp)
  have hp' := hx.trans_le he
  have hk : x/(1-x) ≤ p/(1-p) := by
    rw [div_le_div_iff₀ hr hq]
    linarith only [he]
  obtain ⟨hz,hu⟩ := log_order hx hp he ht hl
  have h1 : (T-x)/(1-x) ≤ (-Real.log (1-p)-p)/(1-p) := by
    convert mul_le_mul hu hk (div_nonneg hx.le hr.le) (hz.trans hu) using 1 <;>
      field_simp
  have h2 : ((T-x)/(1-x))^2*(1-x)/x ≤
      ((-Real.log (1-p)-p)/(1-p))^2*(1-p)/p := by
    convert mul_le_mul (pow_le_pow_left₀ hz hu 2) hk
      (div_nonneg hx.le hr.le) (sq_nonneg _) using 1 <;> field_simp <;> ring
  refine ⟨h1,?_⟩
  unfold denom
  apply add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity)))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (sq_nonneg _))
    hq (by linarith)

end Planar.Z8D