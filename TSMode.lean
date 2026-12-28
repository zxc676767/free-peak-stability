import TSSharp
import TARoot
import TZBase
import TCBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA
def center (n : ℕ) (s : ℝ) := time s (scale n s)
def shape (n : ℕ) (s : ℝ) := TZ.E (s*tau n s) (tau n s/(n:ℝ))
def P (n : ℕ) (s y : ℝ) := TF.T (interval s) n (weight s) (Ref.T s y)*Real.exp (-y)
def height (n : ℕ) (s : ℝ) := P n s (center n s) * tau n s

theorem scale_mem (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : scale n s ∈ interval s := by
  refine ⟨scale_pos hn hs,?_⟩
  rw [scale,← mul_div_assoc,div_lt_iff₀ hs]
  nlinarith

theorem center_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < center n s :=
  time_pos (scale_mem hn hs)

theorem param (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    s*tau n s + tau n s/(n:ℝ) = (tau n s)⁻¹ := by
  have hp := tau_pos hn hs
  have h' : 0 < (n:ℝ) := by positivity
  rw [← one_div,eq_div_iff hp.ne']
  have e := (eq_div_iff hs.ne').mp (tau_sq hn hs)
  field_simp
  nlinarith only [e]

theorem time_scale (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (x : ℝ) :
    Ref.T s (center n s + tau n s*x) =
      scale n s * (1 + tau n s/(n:ℝ) * Ref.T (s*tau n s) x) := by
  have hp := tau_pos hn hs
  have h' : 0 < (n:ℝ) := by positivity
  have e : Real.exp (-s*center n s) = 1-s*scale n s := by
    have he := T_time (scale_mem hn hs)
    change Ref.T s (center n s) = scale n s at he
    rw [← he]
    by_cases h : s = 0
    · simp [h]
    rw [Ref.T,if_neg h,mul_div_cancel₀ _ h,sub_sub_cancel]
  have he : Ref.T s (tau n s*x) = tau n s * Ref.T (s*tau n s) x := by
    by_cases h : s = 0
    · simp [Ref.T,h]
    rw [Ref.T,if_neg h,Ref.T,if_neg (mul_ne_zero h hp.ne'),neg_mul s,neg_mul (s*tau n s),mul_assoc s]
    field_simp
    ring
  rw [Ref.T_add,e,he,center,T_time (scale_mem hn hs),scale]
  field_simp
  ring

theorem scaled_P (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (x : ℝ) :
    (Ioi 0).indicator (P n s) (center n s + tau n s*x) = P n s (center n s) * shape n s x := by
  have hp := tau_pos hn hs
  have h' : 0 < (n:ℝ) := by positivity
  have hpos : center n s + tau n s*x ∈ Ioi 0 ↔
      0 < 1 + tau n s/(n:ℝ)*Ref.T (s*tau n s) x := by
    rw [mem_Ioi,← (Ref.T_strict s).lt_iff_lt,Ref.T_zero,time_scale hn hs,
      mul_pos_iff_of_pos_left (scale_pos hn hs)]
  unfold shape TZ.E
  by_cases h : center n s + tau n s*x ∈ Ioi 0
  · rw [indicator_of_mem h,if_pos (hpos.mp h),P,P,time_scale hn hs,
      show Ref.T s (center n s) = scale n s from T_time (scale_mem hn hs),
      param hn hs,show 1/(tau n s/(n:ℝ)*(tau n s)⁻¹) = (n:ℝ) from by field_simp,
      Real.rpow_natCast,TF.T,TF.T,mul_pow,div_inv_eq_mul,neg_add,Real.exp_add]
    rw [show -(tau n s*x) = -x*tau n s by ring]
    ring
  rw [indicator_of_not_mem h,if_neg (mt hpos.mpr h),mul_zero]

end Planar.TS
