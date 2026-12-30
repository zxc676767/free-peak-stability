import Z9RSlope
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}


namespace Profile
variable (h : Profile f R)
include h

def factor (n : ℕ) (R : ℝ → ℝ) (x : ℝ) := Real.exp (-x)*((n:ℝ)*R x^(n-1))

theorem factor_nn (hx : 0 < x) : 0 ≤ factor n R x := by
  have hx' := h.positive x hx
  unfold factor
  positivity

theorem factor_id (hn : 0 < n) (hx : 0 < x) :
    (n:ℝ)*Z8F.rho f x = factor n R x*R x := by
  rw [h.identity x hx,factor,mul_assoc,mul_assoc,←pow_succ,Nat.sub_add_cancel hn]
  ring

omit h in
theorem weight_pos_arg (hx : 0 < x) : weight f R x = factor n R x*D R x := by
  rw [weight,if_pos hx]
  rfl

theorem gap (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    (y-x)*D R x*D R y ≤ D R x*R y - D R y*R x := by
  linarith only [mul_le_mul_of_nonneg_left (h.tangent hy hx) (h.D_nn hx),
    mul_le_mul_of_nonneg_right (h.D_mono hx hy hxy) (h.positive x hx).le]

theorem order (hn : 0 < n) (x y : ℝ) (hxy : x ≤ y) :
    (y-x)*weight f R x*weight f R y ≤
      (n:ℝ)*(weight f R x*Z8F.rho f y-weight f R y*Z8F.rho f x) := by
  have he (s : ℝ) (hs : s < 0) : weight f R s = 0 ∧ Z8F.rho f s = 0 := by
    simp [weight,Z8F.rho,hs.ne,not_lt.mpr hs.le]
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [(he x hx).1,(he x hx).2]
  · subst x
    rcases hxy.eq_or_lt with e|hy
    · subst y; simp
    have hh : Z8F.rho f 0 = 0 := by simp [Z8F.rho]
    rw [hh,mul_zero,sub_zero,sub_zero,weight_pos_arg hy]
    calc
      _ = weight f R 0 * (factor n R y * (y*D R y)) := by ring
      _ ≤ weight f R 0 * (factor n R y * R y) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.origin hy) (h.factor_nn hy)) (h.w_nn _)
      _ = _ := by rw [←h.factor_id hn hy]; ring
  have hy := hx.trans_le hxy
  rw [weight_pos_arg hx,weight_pos_arg hy,mul_sub,mul_left_comm (n:ℝ) _ (Z8F.rho f y),
    mul_left_comm (n:ℝ) _ (Z8F.rho f x),h.factor_id hn hy,h.factor_id hn hx]
  linarith only [mul_le_mul_of_nonneg_left (h.gap hx hy hxy)
    (mul_nonneg (h.factor_nn hx) (h.factor_nn hy))]

end Profile
end Planar.Z9R
