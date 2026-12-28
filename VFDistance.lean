import VFWindow
import VFDelta

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem small_nonneg (hs : 0 < 1+(n:ℝ)*s) (d : ℝ) : 0 ≤ small n s 0 d := by
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  simp only [pow_zero,mul_one]
  exact (p_pos hs hx.1).le

theorem sandwich (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    (window n s (TS.center n s) d / d -
      small n s 0 d / d * (1-small n s 0 (TS.center n s))) / retain n s d ≤
      V.dist n s (T (-s) d)/d ∧ V.dist n s (T (-s) d)/d ≤ peak n s / retain n s d := by
  obtain ⟨hl,a,ha,hu⟩ := tv_cross hs (T_pos (-s) hd).le
  have hp := (ratio_density hs hd).1
  have hr := TS.center_pos hn hs
  constructor
  · rw [div_le_iff₀ hp,div_mul_eq_mul_div,← sub_div,div_mul_eq_mul_div,mul_comm (V.dist _ _ _)]
    exact div_le_div_of_nonneg_right ((shift_integral hs hd hr.le).symm.trans_le
      (mul_le_mul_of_nonneg_left (hl _ hr.le) hp.le)) hd.le
  rw [div_le_div_iff₀ hd hp,← hu,mul_comm (probe _ _ _ _),shift_integral hs hd ha.le]
  exact (sub_le_self _ (mul_nonneg (small_nonneg hs _) (ratio_density hs ha).1.le)).trans
    (window_upper hn hs ha hd)

theorem distance_limit (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (fun d => V.dist n s (T (-s) d)/d) (𝓝[>] 0) (𝓝 (peak n s)) := by
  have hl := ((window_limit n s (TS.center n s)).sub
    ((small_div hn s).mul_const (1-small n s 0 (TS.center n s)))).div
    (retain_limit n s) one_ne_zero
  have hu := (tendsto_const_nhds (x:=peak n s)).div (retain_limit n s) one_ne_zero
  rw [zero_mul,sub_zero,div_one] at hl
  rw [div_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (sandwich hn hs hd).1
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (sandwich hn hs hd).2

end Planar.V.Flat
