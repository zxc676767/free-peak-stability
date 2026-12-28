import FHPoly
import FHNoise

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FH
variable {a b t x y : ℝ}

theorem hinge_strict (ha : 0 < a) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min y a - (base a + slope a*y)|)/2 <
      Real.exp (-a)*a^2/2 := by
  rw [← integral_Ici_eq_integral_Ioi,← CX.noise_int]
  by_cases hh : a^2 ≤ 2
  · simp only [base,slope,if_pos hh,zero_mul,sub_zero,add_zero]
    rw [const_diff ha.le]
    have ht := Real.exp_lt_exp.mpr (exp_upper ha hh)
    rw [Real.exp_log (by positivity)] at ht
    have hr := mul_lt_mul_of_pos_left ht (Real.exp_pos (-a))
    rw [← Real.exp_add,show -a+(a-1+Real.exp (-a)) = -(1-Real.exp (-a)) by ring] at hr
    linarith only [hr]
  simp only [base,slope,if_neg hh,sub_self,zero_add]
  linarith only [line_diff ha.le,mul_lt_mul_of_pos_left (not_le.mp hh) (Real.exp_pos (-a))]

theorem hinge (ha : 0 ≤ a) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min y a - (base a + slope a*y)|)/2 ≤
      Real.exp (-a)*a^2/2 := by
  rcases ha.eq_or_lt with rfl|hh
  · rw [← integral_Ici_eq_integral_Ioi,← CX.noise_int]
    simp only [base,slope,show (0:ℝ)^2 ≤ 2 by norm_num,if_true,zero_mul,sub_zero,add_zero]
    rw [const_diff le_rfl]
    norm_num
  exact (hinge_strict hh).le

theorem hinge_eq_iff (ha : 0 ≤ a) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*|min y a - (base a + slope a*y)|)/2 =
      Real.exp (-a)*a^2/2 ↔ a = 0 := by
  constructor
  · intro he
    exact le_antisymm (not_lt.mp fun hp => (hinge_strict hp).ne he) ha
  rintro rfl
  refine le_antisymm (hinge ha) ?_
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div]
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
    (abs_nonneg _)) (by norm_num)

end Planar.FH

