import QGPoint
import QGShape
import TGGaussian

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem shape_total (hn : 0 < n) : TS.height n 0 * (∫ x, TS.shape n 0 x) = 1 :=
  TS.total hn (by simp)

theorem shape_int (hn : 0 < n) : Integrable (TS.shape n 0) := by
  by_contra he
  have h := shape_total hn
  rw [integral_undef he,mul_zero] at h
  exact zero_ne_one h

theorem shape_first (hn : 0 < n) : Integrable (fun x => x*TS.shape n 0 x) := by
  by_contra he
  have h := shape_mean hn
  rw [integral_undef he,mul_zero] at h
  exact (show 0 < 1 / Real.sqrt (n:ℝ) by positivity).ne h

theorem root_large (hn : 0 < n) : 1 ≤ Real.sqrt (n:ℝ) :=
  by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)

theorem shape_nonneg (n : ℕ) (x : ℝ) : 0 ≤ TS.shape n 0 x := TZ.E_nn _ _ _

theorem shape_peak (hn : 0 < n) (x : ℝ) : TS.shape n 0 x ≤ 1 := by
  rw [param_eq hn]
  exact TZ.E_le_one (by positivity) (by positivity) _

theorem height_pos (hn : 0 < n) : 0 < TS.height n 0 := by
  have h := shape_total hn
  exact pos_of_mul_pos_left (zero_lt_one.trans_eq h.symm)
    (integral_nonneg (shape_nonneg _))

theorem height_le (hn : 0 < n) : TS.height n 0 ≤ 2/TG.K := by
  have h : TG.K/2 ≤ ∫ x, TS.shape n 0 x := by
    have he := TG.H_tail 0
    rw [TG.H_zero,show TG.K-TG.K/2 = TG.K/2 by ring] at he
    rw [he,← integral_indicator measurableSet_Ioi]
    apply integral_mono (TG.G_int.indicator measurableSet_Ioi) (shape_int hn)
    intro x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hx,param_eq hn]
      exact sign_right (by positivity) (le_of_lt hx)
    rw [indicator_of_not_mem hx]
    exact shape_nonneg _ _
  rw [le_div_iff₀ TG.K_pos]
  nlinarith only [mul_le_mul_of_nonneg_left h (height_pos hn).le,shape_total hn]

end Planar.QG
