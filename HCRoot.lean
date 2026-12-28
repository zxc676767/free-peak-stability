import FGUnique

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}

/-- A lower tangent with a quadratic error. The hypothesis on r is the
pointwise mixed-determinant inequality with d=n−1. -/
theorem root_lower (hd : 1 ≤ d) (hx : |x| ≤ 1/2) (hr : 0 < r)
    (hp : 1+x ≤ r^d) : 1 + x/d - 2*x^2 ≤ r := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx' : 0 < 1+x := by linarith [abs_le.mp hx]
  have h₁ : 1+(d:ℝ)*(r⁻¹-1) ≤ (1+x)⁻¹ := by
    apply le_trans (one_add_mul_le_pow (by linarith [inv_pos.mpr hr] : -2 ≤ r⁻¹-1) d)
    rw [add_sub_cancel,inv_pow]
    exact inv_anti₀ hx' hp
  have h₂ : (d:ℝ)*(1+x) ≤ r*(d+(d-1)*x) := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hr hx').le
    rw [mul_assoc r _ ((1+x)⁻¹),mul_inv_cancel₀ hx'.ne',mul_one] at h₃
    rw [show r * (1+x) * (1+(d:ℝ)*(r⁻¹-1)) = (1+x)*(r+d*(1-r)) by field_simp; ring] at h₃
    linarith only [h₃]
  have hd₀ : 0 < (d:ℝ) := by linarith
  have h₃ : 1/2 ≤ (d:ℝ)+(d-1)*x := by
    nlinarith only [hd',mul_nonneg (sub_nonneg.mpr hd') hx'.le]
  have h₄ : (d:ℝ)-1 ≤ 2*d*(d+(d-1)*x) := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hd₀.le]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<d+(d-1)*x by linarith)
  apply le_trans _ h₂
  field_simp
  rw [div_le_iff₀ hd₀]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg x)]

/-- Inverse Minkowski perturbation. m is V(A[n-1],B), b is |B|,
q is the second mixed-volume energy. The trace estimate enters squared. -/
theorem second_bound (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 2)
    (hmix : b ≤ m^2) (hz : b^2 ≤ z) (he : q=m^2-z)
    (hr : (m-b)^2 ≤ T^2*t^2*q) :
    0 ≤ m-b ∧ m-b ≤ 3*T^2*t^2 ∧ |m-1| ≤ 6*T^2*t^2 ∧ q ≤ 9*T^2*t^2 := by
  have h₁ : 0 ≤ m-b := by
    have hb₀ : 0 ≤ b := by linarith
    have hb₂ : b^2 ≤ b := by nlinarith
    nlinarith
  have h₂ : q ≤ 3*(m-b) := by
    nlinarith only [he,hz,mul_nonneg h₁ (show 0 ≤ 3-m-b by linarith)]
  have h₃ : m-b ≤ 3*T^2*t^2 := by
    rcases h₁.eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_right _ h
    linarith only [hr,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T^2*t^2 by positivity)]
  have h₄ : 1-m ≤ 2*(m-b) := by
    rcases le_total 1 m with h|h
    · linarith
    have hm₀ : b ≤ m := by linarith
    nlinarith only [hmix, mul_nonneg (show 0 ≤ m-1/2 by linarith) (sub_nonneg.mpr h)]
  refine ⟨h₁,h₃,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> linarith

end Planar.HC

