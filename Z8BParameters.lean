import Z8BHyper
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

def atom (a : ℝ) := Real.exp (-a)
def mv (a : ℝ) := a-1+atom a
def vv (a : ℝ) := 1-2*a*atom a-atom a^2
def z (a : ℝ) := mv a / Real.sqrt (vv a)
def velocity (a : ℝ) := evenPart a / Real.sqrt (vv a)^3
def test (a : ℝ) := velocity a * TG.G (z a)

theorem score_eq (a) : score a = atom a - Phi (-(z a)) := by
  rw [score,neg_div]
  rfl

theorem atom_pos (a) : 0 < atom a := Real.exp_pos _

theorem atomD (a) : HasDerivAt atom (-atom a) a := by
  simpa [atom] using (hasDerivAt_id' a).neg.exp

theorem mvD (a) : HasDerivAt mv (1-atom a) a := by
  simpa [mv,sub_eq_add_neg] using ((hasDerivAt_id' a).sub_const 1).add (atomD a)

theorem vvD (a) : HasDerivAt vv (2*atom a*mv a) a := by
  convert (( ((hasDerivAt_id' a).const_mul 2).mul (atomD a)).const_sub 1).sub
    ((atomD a).pow 2) using 1
  norm_num [mv]
  ring

theorem atom_exp (a) : atom a * Real.exp a = 1 := by
  rw [atom,←Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem vv_exp (a) : vv a = atom a * oddPart a := by
  rw [vv,oddPart,mul_sub,mul_sub,atom_exp]
  change 1-2*a*atom a-atom a^2 = 1-atom a*atom a-atom a*(2*a)
  ring

theorem odd_pos (ha : 0 < a) : 0 < oddPart a :=
  lt_of_lt_of_le (by positivity) (odd_min ha.le)

theorem even_pos (ha : 0 < a) : 0 < evenPart a :=
  lt_of_lt_of_le (by positivity) (even_min ha.le)

theorem vv_pos (ha : 0 < a) : 0 < vv a := by
  rw [vv_exp]
  exact mul_pos (atom_pos _) (odd_pos ha)

theorem mv_nn (a) : 0 ≤ mv a := by
  rw [mv,atom]
  linarith only [Real.add_one_le_exp (-a)]

theorem z_nn (a) : 0 ≤ z a := div_nonneg (mv_nn a) (Real.sqrt_nonneg _)

theorem velocity_pos (ha : 0 < a) : 0 < velocity a :=
  div_pos (even_pos ha) (pow_pos (Real.sqrt_pos.mpr (vv_pos ha)) _)

theorem gap_identity (a) : (1-atom a)*vv a - atom a*mv a^2 = atom a*evenPart a := by
  rw [vv,mv,evenPart]
  conv_rhs => rw [mul_sub,mul_sub,mul_add,atom_exp]
  change (1-atom a)*(1-2*a*atom a-atom a^2) - atom a*(a-1+atom a)^2 =
    1+atom a*atom a-atom a*2-atom a*a^2
  ring

theorem zD (ha : 0 < a) : HasDerivAt z (atom a * velocity a) a := by
  have h := vv_pos ha
  have hs := Real.sqrt_pos.mpr h
  convert (mvD a).div ((vvD a).sqrt h.ne') hs.ne' using 1
  unfold velocity
  have hf := Real.sq_sqrt h.le
  generalize Real.sqrt (vv a) = s at hs hf ⊢
  field_simp
  have he := gap_identity a
  rw [← hf] at he
  linarith only [congrArg (fun x => x*s^3) he]

end Planar.Z8B
