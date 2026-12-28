import LLBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

theorem power_diff (h : 0 < r) (hr : r ≤ 1) (m : ℕ) :
    1-r^m ≤ (m:ℝ)*(1-r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_one₀ h.le hr (n:=m))
        (sub_nonneg.mpr hr)]

theorem curvature (h : 0 < r) (hr : r ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    (1-r)^2 ≤ 4*((1+r^m)/2-((1+r)/2)^m) := by
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ m _ ih =>
    have he := pow_le_pow_left₀ h.le (show r ≤ (1+r)/2 by linarith) m
    rw [pow_succ r m,pow_succ ((1+r)/2) m]
    linarith only [ih,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hr)]

theorem gap (hn : 0<n) : LL.Gap n := by
  intro r h hr
  have h1 := curvature h hr (m:=n+1) (by omega)
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h.le hr))
    (power_diff h hr (n+1)) 2
  rw [mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  linarith only [h3,sq_nonneg (1-r^(n+1))]

theorem increment (ha : 0 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (m : ℕ) :
    b^m-a^m ≤ (b+t)^m-(a+t)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx := mul_le_mul_of_nonneg_left ih ha
    have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hb)
      (le_add_of_nonneg_right ht) m) (sub_nonneg.mpr hb)
    have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ha ht)
      (add_le_add_right hb t) m) ht
    simp only [pow_succ]
    linarith only [hx,hy,hz]

end Planar.LM
