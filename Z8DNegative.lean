import Z8DCubic
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


def lowerSpread (p q a b β : ℝ) := a^2*q/p+2*a*b+b^2*(p+β/3)/q
def denom (p q m h l : ℝ) := h^2*q/p+2*m*h+m^2*(p+l/3)/q

theorem lift_variance_lower {β : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (h : a^2/p + b^2*(1+β/3)/q ≤ C^2 + (a-b)^2) :
    lowerSpread p q a b β ≤ C^2 := by
  have e : lowerSpread p q a b β = a^2/p + b^2*(1+β/3)/q - (a-b)^2 := by
    unfold lowerSpread
    field_simp
    rw [show q = 1-p by linarith]
    ring
  rw [e]
  linarith only [h]

theorem lift_negative {β l : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hh : 0 ≤ h) (hm : 0 < m) (hu : 0 < u)
    (hC : 0 < C) (hb : 0 < b)
    (ha : q^2*h ≤ a) (he : C*u = b-a)
    (hβ : b = β*q^2) (hβ' : l ≤ β) (hβ'' : β ≤ m)
    (hv : lowerSpread p q a b β ≤ C^2) :
    h < m ∧ u^2*denom p q m h l ≤ (m-h)^2 := by
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have hg : h*b ≤ m*a := by
    rw [hβ]
    calc
      _ ≤ h*(m*q^2) := by gcongr
      _ = m*(q^2*h) := by ring
      _ ≤ _ := by gcongr
  have hg' : 0 < m-h := by
    apply pos_of_mul_pos_left _ hb.le
    linarith only [hg,congrArg (m*·) he,mul_pos hm (mul_pos hC hu)]
  have hj : m*C*u ≤ (m-h)*b := by
    linarith only [hg,congrArg (m*·) he]
  have hs : b^2 * denom p q m h l ≤ m^2*C^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hg 2) hq.le) hp.le
    have h2 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*m*b)
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show p+l/3 ≤ p+β/3 by linarith) (by positivity : 0 ≤ m^2*b^2)) hq.le
    unfold denom lowerSpread
    simp only [div_eq_mul_inv] at h1 h3 ⊢
    linarith only [h1,h2,h3]
  refine ⟨sub_pos.mp hg',?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg u),
    pow_le_pow_left₀ (by positivity) hj 2]

end Planar.Z8D