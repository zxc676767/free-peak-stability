import HWThreshold
import HWWarp

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
/-- Finite certificate for the three gamma quantile equations.
Its geometric interpretation uses the first variation theorem in the paper. -/
theorem certificate (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (tx : tail3 x = 3*(1-61/1000)) (ty : tail3 y = 3*(1-(-61/1000)))
    (tz : tail2 z = 1-(-61/1000)) :
    BoxBounds (mass3 x) (mass3 y) (mass2 z) ∧
    0 < energy ∧ 261356/1000000 < numerator / Real.sqrt energy :=
  ⟨box_bounds (high hx tx) (low hy ty) (zero_face hz tz),strict_gain⟩

theorem mass_upper (hx : 0 ≤ x) : mass3 x ≤ 9 * exp (-3) := by
  have hu : x/3 ≤ exp (x/3-1) := by linarith [Real.add_one_le_exp (x/3-1)]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ x/3) hu 3) (exp_pos (-x)).le
  rw [← exp_nat_mul,← Real.exp_add] at hh
  norm_num at hh
  rw [show 3*(x/3-1)+ -x = -3 by ring] at hh
  unfold mass3
  linarith only [hh]

theorem exp_one : (2.71828:ℝ) < exp 1 := by
  have hu := (abs_le.mp (Real.exp_bound (x := 1) (by norm_num) (by decide : 0 < 11))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

/-- The product bound in FG for n=3,s=0, even if one drops the minimum
with G and maximizes F alone, is smaller than 0.259. -/
theorem product_ceiling (hx : 0 ≤ x) :
    Real.sqrt 12 * mass3 x / 6 < 259/1000 := by
  have he : (2.71828:ℝ) < exp 1 := exp_one
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828) he.le 3
  rw [← exp_nat_mul] at h3
  norm_num at h3
  have hs : Real.sqrt 12 ≤ 34642/10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul hs (mass_upper hx) (by unfold mass3; positivity) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 6))
  rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_iff₀ (by norm_num : (0:ℝ)<6),
    div_lt_iff₀ (exp_pos _)]
  linarith only [h3]
end Planar.Warp
