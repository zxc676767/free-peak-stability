import BPRatio

/-! Strict ordering of the two families and a witness of nonconstancy. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem low_ratio (s : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Ratio (low s a) (low s b) := by
  intro x y hx hxy
  have hT := T_strict s hxy
  rcases le_total (T s x) a with h|h
  · simp only [low,min_eq_left h,min_eq_left (h.trans hab)]
    rw [mul_comm (min _ _)]
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hab) (T_pos s hx).le
  · unfold low
    rw [min_eq_right h,min_eq_right (h.trans hT.le)]
    exact mul_le_mul_of_nonneg_left (min_le_min hT.le le_rfl) ha.le

theorem low_strict (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a)
    (hsa : s*a < 1) (hab : a < b) :
    avg n (low s a) < avg n (low s b) := by
  obtain ⟨x,hx,he⟩ := reach ha hsa
  have hxy := lt_add_one x
  refine avg_strict (low_arc s ha) (low_arc s (ha.trans hab)) hn hs
    (((T_continuous s).min continuous_const).continuousOn)
    (((T_continuous s).min continuous_const).continuousOn) (low_ratio s ha hab.le)
    hx (hx.trans hxy) ?_
  have h : a < T s (x+1) := he ▸ T_strict s hxy
  unfold low
  rw [he,min_self,min_eq_left hab.le,min_eq_right h.le]
  exact mul_lt_mul_of_pos_left (lt_min h hab) ha

theorem high_ratio (s : ℝ) (hcd : c ≤ d) : Ratio (high s d) (high s c) := by
  intro x y _ hxy
  unfold high
  linarith only [mul_nonneg (sub_nonneg.mpr hcd) (sub_nonneg.mpr (T_strict s hxy).le)]

theorem high_strict (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) (hcd : c < d) :
    avg n (high s d) < avg n (high s c) := by
  refine avg_strict (high_arc s (hc.trans hcd.le)) (high_arc s hc) hn hs
    (((T_continuous s).add continuous_const).continuousOn)
    (((T_continuous s).add continuous_const).continuousOn) (high_ratio s hcd.le)
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 2 by norm_num) ?_
  unfold high
  linarith only [mul_pos (sub_pos.mpr hcd) (sub_pos.mpr (T_strict s one_lt_two))]

theorem moment_congr (n : ℕ) (he : ∀ y > 0, F y = G y) (k : ℕ) :
    moment n F k = moment n G k := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [he _ hy]

theorem avg_congr (n : ℕ) (he : ∀ y > 0, F y = G y) :
    avg n F = avg n G := by rw [avg,avg,moment_congr n he,moment_congr n he]

theorem var_congr (n : ℕ) (he : ∀ y > 0, F y = G y) :
    var n F = var n G := by rw [var,var,moment_congr n he,moment_congr n he,avg_congr n he]

theorem exists_rise (h : Arc s F) (hc : 0 < avg n F) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ F x < F y := by
  by_contra! hne
  have he (y : ℝ) (hy : 0 < y) : F y = F 1 * (1:ℝ) := by
    rw [mul_one]
    exact le_antisymm (hne 1 y zero_lt_one hy) (hne y 1 hy zero_lt_one)
  have hh := avg_congr (G:=fun _ => F 1*1) n he
  rw [avg_scale n (fun _ => 1) (h.pos 1 zero_lt_one),unit_avg] at hh
  exact hc.ne' hh

end Planar.BP

