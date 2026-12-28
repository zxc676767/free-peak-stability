import VFDensity
import TZSlope

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

open TA

theorem peak_bound (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    ref n s y ≤ peak n s := by
  have hp := tau_pos hn hs
  let t := (y-TS.center n s)/tau n s
  have e : TS.center n s + tau n s*t = y := by
    rw [show tau n s*t = y-TS.center n s from mul_div_cancel₀ _ hp.ne']
    ring
  have hid : TS.P n s = ref n s := by
    ext x
    rw [TS.P,TF.T,TL.J_eq,Flat.p_formula]
    ring
  have he := TS.scaled_P hn hs t
  rw [e,hid,indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)] at he
  rw [he,peak]
  apply mul_le_of_le_one_right
  · rw [Flat.p_formula]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (T_pos s (TS.center_pos hn hs)).le _)) (mass_pos (T_arc s) hs).le
  apply TZ.E_le_one (div_pos hp (by positivity))
  rw [TS.param hn hs]
  exact inv_pos.mpr hp

end Planar.V
