import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

def slope (s l : ℝ) := if (1+s)*l^2 ≤ 2 then
  (if s ≤ 0 then 0 else s*((1+s)*Ref.T s l-(1-Real.exp (-((1+s)*l)))))
  else 1-Real.exp (-((1+s)*l))

def base (s l : ℝ) := (1-Real.exp (-((1+s)*l)) - slope s l)/(1+s)

theorem slope_meas (s : ℝ) : Measurable (slope s) := by
  unfold slope
  have := (T_continuous s).measurable
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
  · by_cases h : s ≤ 0 <;> simp only [h,if_false,if_true] <;> fun_prop
  fun_prop

theorem base_meas (s : ℝ) : Measurable (base s) := by
  unfold base
  have := slope_meas s
  fun_prop

end Planar.FSH

