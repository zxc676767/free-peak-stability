import FSHSigns
import FSMin

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open FSH
variable {s l a b t x y : ℝ}

theorem weights (hs : 0 < 1+s) (hl : 0 ≤ l) :
    FSH.base s l + FSH.slope s l/(1+s) = (1-Real.exp (-((1+s)*l)))/(1+s) := by
  have := slope_nn hs hl
  rw [base,← add_div,sub_add_cancel]

theorem weights_le (hs : 0 < 1+s) (hl : 0 ≤ l) :
    FSH.base s l ≤ l*Real.exp (-((1+s)*l)) +
      ((1+s)*Real.exp (2+(1+s)))*(Real.exp (-((1+s)*l))*l^2) := by
  by_cases hc : (1+s)*l^2 ≤ 2
  · have hk : (1+s)*l ≤ 2+(1+s) := by
      rcases le_total l 1 with h|h
      · linarith only [mul_le_mul_of_nonneg_left h hs.le]
      linarith only [hc,mul_le_mul_of_nonneg_left (by nlinarith : l ≤ l^2) hs.le,hs]
    have h₁ : 1-Real.exp (-((1+s)*l)) ≤ (1+s)*l :=
      by linarith only [Real.add_one_le_exp (-((1+s)*l))]
    have h₂ : base s l ≤ l := by
      rw [base,div_le_iff₀ hs]
      linarith only [slope_nn hs hl,h₁]
    have h₃ : 1 ≤ Real.exp (2+(1+s))*Real.exp (-((1+s)*l)) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [hk]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hl,
      mul_le_mul_of_nonneg_left h₃ (mul_nonneg hs.le (sq_nonneg l))]
  rw [base,FSH.slope,if_neg hc,sub_self,zero_div]
  positivity

end Planar.FS

