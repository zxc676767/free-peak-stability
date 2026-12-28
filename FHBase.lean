import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FH
variable {a b t x y : ℝ}

def slope (a : ℝ) := if a^2 ≤ 2 then 0 else 1-Real.exp (-a)
def base (a : ℝ) := 1-Real.exp (-a)-slope a

theorem slope_meas : Measurable slope :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    (by fun_prop)

theorem base_meas : Measurable base :=
  (measurable_const.sub (measurable_id.neg.exp)).sub slope_meas

theorem weight_nn (ha : 0 ≤ a) : 0 ≤ 1-Real.exp (-a) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem slope_nn (ha : 0 ≤ a) : 0 ≤ slope a := by
  rw [slope]; split
  · exact le_rfl
  exact weight_nn ha

theorem base_nn (ha : 0 ≤ a) : 0 ≤ base a := by
  rw [base,slope]; split
  · rw [sub_zero];exact weight_nn ha
  exact sub_nonneg.mpr le_rfl

theorem weight_le (_ha : 0 ≤ a) : 1-Real.exp (-a) ≤ a := by
  linarith only [Real.add_one_le_exp (-a)]

theorem slope_le (ha : 0 ≤ a) : slope a ≤ 1-Real.exp (-a) :=
  sub_nonneg.mp (base_nn ha)

theorem base_le (ha : 0 ≤ a) : base a ≤ 1-Real.exp (-a) :=
  sub_le_self _ (slope_nn ha)

end Planar.FH

