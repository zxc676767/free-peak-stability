import FSHBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

theorem w_le (hs : 0 < 1+s) (hl : 0 ≤ l) : Real.exp (-((1+s)*l)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hl))

theorem product (s l : ℝ) : Real.exp (-((1+s)*l)) = Real.exp (-s*l) * Real.exp (-l) := by
  rw [← Real.exp_add];congr 1;ring

theorem T_nn (s : ℝ) (hl : 0 ≤ l) : 0 ≤ T s l := by
  rcases hl.eq_or_lt with rfl|h
  · rw [T_zero]
  exact (T_pos s h).le

theorem t_id (s l : ℝ) : 1 - Real.exp (-s*l) = s*T s l := by
  by_cases h : s = 0
  · simp [h]
  rw [T,if_neg h,mul_div_cancel₀ _ h]

theorem base_eq (hs : 0 < s) (hc : (1+s)*l^2 ≤ 2) :
    base s l = Real.exp (-s*l)*(1-Real.exp (-l)) := by
  rw [base,slope,if_pos hc,if_neg (not_le.mpr hs),T,if_neg hs.ne',product]
  field_simp
  ring

theorem slope_eq (hs : 0 < s) (hc : (1+s)*l^2 ≤ 2) :
    1-slope s l = Real.exp (-s*l)*(1+s-s*Real.exp (-l)) := by
  rw [slope,if_pos hc,if_neg (not_le.mpr hs),T,if_neg hs.ne',product]
  field_simp
  ring

theorem slope_nn (hs : 0 < 1+s) (hl : 0 ≤ l) : 0 ≤ slope s l := by
  by_cases hc : (1+s)*l^2 ≤ 2
  · rcases le_or_gt s 0 with h|h
    · rw [slope,if_pos hc,if_pos h]
    have hv : 1+s-s*Real.exp (-l) ≤ Real.exp (s*l) := by
      linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l)) h.le,
        Real.add_one_le_exp (s*l)]
    have hu := mul_le_mul_of_nonneg_left hv (Real.exp_pos (-s*l)).le
    rw [← slope_eq h hc,← Real.exp_add,show -s*l+s*l=0 by ring,Real.exp_zero] at hu
    linarith only [hu]
  rw [slope,if_neg hc]
  exact sub_nonneg.mpr (w_le hs hl)

theorem base_nn (hs : 0 < 1+s) (hl : 0 ≤ l) : 0 ≤ base s l := by
  by_cases hc : (1+s)*l^2 ≤ 2
  · rcases le_or_gt s 0 with h|h
    · rw [base,slope,if_pos hc,if_pos h,sub_zero]
      exact div_nonneg (sub_nonneg.mpr (w_le hs hl)) hs.le
    rw [base_eq h hc]
    exact mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)))
  rw [base,slope,if_neg hc,sub_self,zero_div]

end Planar.FSH

