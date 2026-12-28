import RefBase
import RefSplit

/-! Truncated exponential weights are bounded even when s is negative. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open Center
variable {s y a : ℝ} {n : ℕ}

def trunc (y : ℝ) := (Iic y).indicator Real.exp

theorem trunc_integrable (n : ℕ) (s y : ℝ) :
    Integrable (fun x => trunc y (W n s x)) (cube n) := by
  have hm := (Real.measurable_exp.indicator (measurableSet_Iic (a:=y))).comp (W_measurable n s)
  refine (integrable_const (Real.exp y)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases h : W n s x ≤ y
  · rw [trunc, indicator_of_mem (mem_Iic.mpr h),Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr h
  · rw [trunc,indicator_of_not_mem (show W n s x ∉ Iic y from h),norm_zero]
    exact (Real.exp_pos _).le

theorem trunc_integral (n : ℕ) (s y : ℝ) :
    (∫ x, trunc y (W n s x) ∂cube n) =
    ∫ x in {x | W n s x ≤ y}, Real.exp (W n s x) ∂cube n := by
  rw [← integral_indicator (measurableSet_le (W_measurable n s) (measurable_const (a:=y)))]
  simp [trunc, indicator]

theorem trunc_shift (n : ℕ) (s y a : ℝ) :
    (∫ x, trunc y (W n s x + a) ∂cube n) =
      Real.exp a * ∫ x, trunc (y-a) (W n s x) ∂cube n := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : W n s x ≤ y-a
  · rw [trunc,trunc,indicator_of_mem (mem_Iic.mpr h),
      indicator_of_mem (mem_Iic.mpr (le_sub_iff_add_le.mp h)),Real.exp_add,mul_comm]
  · rw [trunc,trunc,indicator_of_not_mem (show W n s x ∉ Iic (y-a) from h),
      indicator_of_not_mem (show W n s x + a ∉ Iic y from fun he => h (le_sub_iff_add_le.mpr he)),mul_zero]

theorem trunc_zero (hs : 0 < 1 + (n:ℝ)*s) (hy : y < 0) :
    (∫ x, trunc y (W n s x) ∂cube n) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [W_nonneg hs] with x hx
  exact indicator_of_not_mem (show W n s x ∉ Iic y from not_le.mpr (hy.trans_le hx)) _

end Planar.Ref
