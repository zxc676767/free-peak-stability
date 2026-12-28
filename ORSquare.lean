import ORScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

theorem three (x y z : ℝ) : (x+y+z)^2≤3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem small_square {d θ c l M f : ℝ}
    (_hd : 0<d) (hc : |b-θ*a|≤c*l) (hl : 0≤l) (hs : l≤ε) (hm : 0≤θ)
    (hθ : θ≤M) (hr : |θ-1|≤ε) :
    |b/d-f|^2 ≤ (3*c^2*ε)*l/d^2+(3*M^2)*|a/d-f|^2+3*ε^2*f^2 := by
  have hh := three ((b-θ*a)/d) (θ*(a/d-f)) ((θ-1)*f)
  rw [show (b-θ*a)/d+θ*(a/d-f)+(θ-1)*f=b/d-f by ring,div_pow,
    mul_pow,mul_pow] at hh
  rw [sq_abs,sq_abs]
  have h₁ : (b-θ*a)^2≤c^2*(ε*l) := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs,mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (by simpa only [sq] using mul_le_mul_of_nonneg_right hs hl) (sq_nonneg _))
  have h₂ := pow_le_pow_left₀ hm hθ 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₃
  rw [show 3*c^2*ε*l/d^2 = 3*(c^2*(ε*l)/d^2) by ring]
  linarith only [hh,div_le_div_of_nonneg_right h₁ (sq_nonneg d),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (a/d-f)),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg f)]

end Planar.OR
