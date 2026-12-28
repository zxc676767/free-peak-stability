import JGBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

/-- Exact maximum of the weighted log power. -/
theorem weighted_log_le {j : ℕ} (hj : 0 < j) (hx : x ∈ Icc (0:ℝ) 1) :
    x * |Real.log x|^j ≤ (j:ℝ)^j / Real.exp j := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,zero_mul];positivity
  let y := -Real.log x
  have hy : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos h.le hx.2)
  have hj' : (0:ℝ) < j := by positivity
  have hh : y ≤ j * Real.exp (y/j-1) := (div_le_iff₀' hj').mp
    (by simpa using Real.add_one_le_exp (y/j-1))
  rw [abs_of_nonpos (Real.log_nonpos h.le hx.2)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hh j) h.le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,show (j:ℝ)*(y/j-1)=y-j by field_simp,Real.exp_sub]
  rw [show y = -Real.log x from rfl,Real.exp_neg,Real.exp_log h]
  field_simp
  ring

theorem weighted_log_max {j : ℕ} (hj : 0 < j) :
    IsGreatest ((fun x : ℝ => x * |Real.log x|^j) '' Icc (0:ℝ) 1)
      ((j:ℝ)^j / Real.exp j) := by
  refine ⟨⟨Real.exp (-(j:ℝ)),⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (by simp)⟩,?_⟩,?_⟩
  · dsimp only
    rw [Real.log_exp,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),Real.exp_neg]
    ring
  rintro _ ⟨x,hx,rfl⟩
  exact weighted_log_le hj hx

end Planar.JG
