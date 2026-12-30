import Z8EDeriv
import Z8EJump
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}



open MeasureTheory QC

theorem Phi_minus (t : ℝ) : Phi (-t) = 1-Phi t := by
  rw [Phi,Phi,TG.H_neg,sub_div,div_self TG.K_pos.ne']

theorem tail_left (t : ℝ) : 1-Phi |t| ≤ 1-Phi t :=
  sub_le_sub_left (QS.Phi_inc.monotone (le_abs_self t)) _

theorem tail_right (t : ℝ) : 1-Phi |t| ≤ Phi t := by
  have he := QS.Phi_inc.monotone (neg_le_abs t)
  rw [Phi_minus] at he
  linarith

def regular (t s : ℝ) : ℝ :=
  if s ≤ t then (1-Phi t)*second (-s) else Phi t*second s

theorem regular_lower (t s : ℝ) :
    (1-Phi |t|)*second |s| ≤ regular t s := by
  rw [regular]
  split
  · exact mul_le_mul (tail_left _) (second_decr (neg_le_abs s))
      (second_nn _) (sub_nonneg.mpr (Phi_bounds _).2)
  exact mul_le_mul (tail_right _) (second_decr (le_abs_self s))
    (second_nn _) (Phi_bounds _).1

theorem regular_nn (t s : ℝ) : 0 ≤ regular t s :=
  (mul_nonneg (sub_nonneg.mpr (Phi_bounds _).2) (second_nn _)).trans
    (regular_lower t s)

/-- A tangent at 1.35 and a quadratic majorant of |s| combine directly.
No assumptions about the law of Y enter the pointwise inequality. -/
theorem regular_point (t s : ℝ) :
    second 1.35*(1-Phi |t|) - ((1-Phi |t|)*third 1.35*(10/27))*(s^2-1.35^2) ≤
      regular t s := by
  refine le_trans ?_ (regular_lower t s)
  have hs : 2.7*(|s|-1.35) ≤ s^2-1.35^2 := by
    have h := sq_nonneg (|s|-1.35)
    nlinarith only [h,sq_abs s]
  have ht := sub_nonneg.mpr (Phi_bounds |t|).2
  linarith only [mul_le_mul_of_nonneg_left (second_tangent 1.35 |s|) ht,
    mul_le_mul_of_nonneg_left hs (mul_nonneg ht (third_nn 1.35))]

theorem regular_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun u => u^2) μ) (he : ∫ u, u^2 ∂μ ≤ 1.8)
    (hr : Integrable (regular t) μ) :
    second 1.35*(1-Phi |t|) ≤ ∫ u, regular t u ∂μ := by
  let c := (1-Phi |t|)*third 1.35*(10/27)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sub_nonneg.mpr (Phi_bounds _).2)
    (third_nn _)) (by norm_num)
  have hi := (integrable_const (second 1.35*(1-Phi |t|))).sub
    ((h₂.sub (integrable_const (1.35^2 : ℝ))).const_mul c)
  have hu := integral_mono hi hr (regular_point t)
  have hb : Integrable (fun u => u^2-1.35^2) μ := h₂.sub (integrable_const _)
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (integrable_const _) (hb.const_mul c),
    integral_const_mul, integral_const_mul, integral_sub h₂ (integrable_const _)] at hu
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hu
  linarith only [hu,mul_nonpos_of_nonneg_of_nonpos hc
    (show (∫ u, u^2 ∂μ)-1.35^2 ≤ 0 by linarith only [he])]

theorem jump_unit (ht : 0 ≤ t) : jump t ≤ 1 := by
  have he : top t = Phi t * mills t := by rw [top,mills,mul_div_assoc]
  rw [jump,he]
  refine max_le ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (mills_slope t) (Phi_bounds t).1]
  exact (sub_le_self _ (mul_nonneg ht (mul_nonneg (Phi_bounds _).1 (mills_nn _)))).trans
    (Phi_bounds t).2

end Planar.Z8E