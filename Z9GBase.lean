import Z9GScale
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}

theorem four (x : ℝ) : Real.exp x ^ 4 = Real.exp (4*x) := by
  rw [←Real.exp_nat_mul]
  norm_num

theorem L2 : 0.37 ≤ L 2 := by
  have he := Real.exp_bound (x:=-5/12) (by norm_num [abs_div,abs_neg]) (by decide : 0 < 9)
  norm_num [abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at he
  have h : 0.6592 ≤ Real.exp (-5/12) := by linarith only [(abs_le.mp he).1]
  have h' := pow_le_pow_left₀ (by norm_num) h 4
  rw [four,show (4:ℝ)*(-5/12) = -(2-1/3) by norm_num] at h'
  have hs : 1.414 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold L cut HD.w
  push_cast
  norm_num [Nat.factorial] at h' ⊢
  linarith only [mul_le_mul h' hs (by norm_num) (Real.exp_pos _).le]

theorem L3 : 0.38 ≤ L 3 := by
  have he := Real.exp_bound (x:=-2/3) (by norm_num [abs_div,abs_neg]) (by decide : 0 < 9)
  norm_num [abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at he
  have h : 0.5134 ≤ Real.exp (-2/3) := by linarith only [(abs_le.mp he).1]
  have h' := pow_le_pow_left₀ (by norm_num) h 4
  rw [four,show (4:ℝ)*(-2/3) = -(3-1/3) by norm_num] at h'
  have hs : 1.732 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold L cut HD.w
  push_cast
  norm_num [Nat.factorial] at h' ⊢
  linarith only [mul_le_mul h' hs (by norm_num) (Real.exp_pos _).le]

end Planar.Z9G