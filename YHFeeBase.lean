import YHResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YH
open Ref XT
variable {n : ℕ} {s c d y z : ℝ}

variable {r : ℝ}

/-- Normalized scalar absolute deviation of the centered reciprocal clock. -/
def fee (n : ℕ) (s r h : ℝ) :=
  (∫ y in Ioi 0, w n s y * |((T s y)⁻¹-q n s)*r-h|)/FG.J n s 0

theorem fee_neg (n : ℕ) (s r h : ℝ) : fee n s (-r) (-h) = fee n s r h := by
  unfold fee
  simp only [mul_neg,neg_sub_neg,abs_sub_comm h]

theorem fee_height_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (r h : ℝ) :
    IntegrableOn (fun y => w n s y * |((T s y)⁻¹-q n s)*r-h|) (Ioi 0) := by
  refine (((signed_int hs (q n s)).mul_const r).sub ((w_int hs).mul_const h)).abs.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change |signed n s (q n s) y*r-w n s y*h|=_
  rw [signed,←w_inv hn s hy,mul_comm (q n s),←mul_sub,mul_assoc,←mul_sub,abs_mul,
    abs_of_pos (w_pos n s hy)]

theorem fee_integral (hs : 0<1+(n:ℝ)*s) (r h : ℝ) :
    (∫ y in Ioi 0, w n s y * |((T s y)⁻¹-q n s)*r-h|) = fee n s r h * FG.J n s 0 := by
  rw [fee,div_mul_cancel₀ _ (FG.J_pos hs).ne']

theorem fee_test_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (c r h : ℝ) :
    IntegrableOn (fun y => w n s y * (sign n s c y*(((T s y)⁻¹-q n s)*r-h))) (Ioi 0) := by
  refine (((price_int hn hs c).mul_const r).sub ((sign_int hs c).mul_const h)).congr ?_
  filter_upwards with y
  simp only [Pi.sub_apply]
  ring

theorem fee_test (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (r h : ℝ) :
    (∫ y in Ioi 0, w n s y * (sign n s c y*(((T s y)⁻¹-q n s)*r-h))) =
      (r*price n s c-c*h)*FG.J n s 0 := by
  have h₁ (y) : w n s y * (sign n s c y*(((T s y)⁻¹-q n s)*r-h)) =
      w n s y * (sign n s c y*((T s y)⁻¹-q n s))*r - w n s y*sign n s c y*h := by ring
  simp_rw [h₁]
  rw [integral_sub ((price_int hn hs c).mul_const r) ((sign_int hs c).mul_const h),
    integral_mul_const,integral_mul_const,price_integral hs,sign_integral hs hc]
  ring

theorem fee_test_le (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (r h : ℝ) :
    r * price n s c - c*h ≤ fee n s r h := by
  apply le_of_mul_le_mul_right _ (FG.J_pos hs)
  rw [←fee_test hn hs hc,←fee_integral hs]
  apply integral_mono_ae (fee_test_int hn hs c r h) (fee_height_int hn hs r h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  apply mul_le_mul_of_nonneg_left _ (w_pos n s hy).le
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_sign,one_mul]

theorem fee_le (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hr : 0≤r) (h : ℝ) :
    r * price n s c - c*h ≤ fee n s r h :=
  by simpa only [abs_of_nonneg hr] using fee_test_le hn hs hc |r| h

theorem fee_at (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hr : 0≤r) :
    fee n s r (r*(a n s c-q n s)) = r * price n s c - c*(r*(a n s c-q n s)) := by
  apply mul_right_cancel₀ (FG.J_pos hs).ne'
  rw [←fee_test hn hs hc,←fee_integral hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [show ((T s y)⁻¹-q n s)*r-r*(a n s c-q n s)=((T s y)⁻¹-a n s c)*r by ring,
    abs_mul,abs_of_nonneg hr,←mul_assoc (sign n s c y),sign_abs hs hc hy]

end Planar.YH
