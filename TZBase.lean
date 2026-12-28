import RefBase

/-! Height-normalized density on the shifted scale and its log derivative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TZ
open Ref
variable {a b x y z : ℝ}

def E (a b x : ℝ) := if 0 < 1+b*T a x then
    Real.exp (-x/(a+b)) * (1+b*T a x)^((1:ℝ)/(b*(a+b))) else 0

def H (a b x : ℝ) := -x/(a+b) + Real.log (1+b*T a x)/(b*(a+b))
def score (a b x : ℝ) := -T a x / (1+b*T a x)

theorem E_meas (a b : ℝ) : Measurable (E a b) := by
  have hm := (T_continuous a).measurable
  unfold E
  exact Measurable.ite (measurableSet_lt measurable_const
    (measurable_const.add (measurable_const.mul hm))) (by fun_prop) measurable_const

theorem E_nn (a b x : ℝ) : 0 ≤ E a b x := by
  unfold E
  split
  · next h => exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h _)).le
  exact le_rfl

theorem E_exp (hx : 0 < 1+b*T a x) : E a b x = Real.exp (H a b x) := by
  rw [E,if_pos hx,Real.rpow_def_of_pos hx,H,Real.exp_add,mul_one_div]

@[simp] theorem H_zero (a b : ℝ) : H a b 0 = 0 := by simp [H,T_zero]
@[simp] theorem score_zero (a b : ℝ) : score a b 0 = 0 := by simp [score,T_zero]
@[simp] theorem E_zero (a b : ℝ) : E a b 0 = 1 := by simp [E,T_zero]

theorem T_derivative (a x : ℝ) : HasDerivAt (T a) (1-a*T a x) x := by
  have he : 1-a*T a x = Real.exp (-a*x) := by
    by_cases h : a = 0
    · simp [h]
    rw [T,if_neg h,mul_div_cancel₀ _ h,sub_sub_cancel]
  rw [he]
  exact T_deriv _ _

theorem H_deriv (hb : 0 < b) (hp : 0 < a+b) (hx : 0 < 1+b*T a x) :
    HasDerivAt (H a b) (score a b x) x := by
  unfold H
  have ha := ((hasDerivAt_id' x).neg.div_const (a+b))
  have hc := ((((T_derivative a x).const_mul b).const_add 1).log hx.ne').div_const (b*(a+b))
  convert ha.add hc using 1
  unfold score
  field_simp
  ring

theorem supported (hb : 0 < b) (hx : 0 < 1+b*T a x) (hxy : x ≤ y) :
    0 < 1+b*T a y := by
  exact hx.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left
    ((T_strict a).monotone hxy) hb.le) _)

theorem score_anti (hx : 0 < 1+b*T a x) (hy : 0 < 1+b*T a y) (hxy : x ≤ y) :
    score a b y ≤ score a b x := by
  rw [score,score,div_le_div_iff₀ hy hx]
  linarith only [(T_strict a).monotone hxy]

end Planar.TZ
