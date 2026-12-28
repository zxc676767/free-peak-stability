import KAMap
noncomputable section
namespace Planar.LJ
variable {t : ℝ}

theorem left_factor (ht : 0 ≤ t) (he : t ≤ 1/2) (n : ℕ) :
    ((1-t)^n)⁻¹ ≤ 1+2*2^n*t := by
  have h : (1-t)⁻¹ ≤ 1+2*t := by
    rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-t)]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr he)]
  have hp : 0 < (1-t)⁻¹ := inv_pos.mpr (by linarith)
  have hh : (1-t)⁻¹ ≤ 2 := by linarith
  have H (m : ℕ) : ((1-t)^m)⁻¹ ≤ 1+2*(2^m-1)*t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,mul_inv,pow_succ]
      refine (mul_le_mul_of_nonneg_right ih hp.le).trans ?_
      have hn : 0 ≤ 2*((2:ℝ)^m-1)*t :=
        mul_nonneg (mul_nonneg (by norm_num)
          (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) ht
      linarith only [mul_le_mul_of_nonneg_left hh hn,h]
  linarith only [H n,ht]

theorem any_factor (t : ℝ) (n : ℕ) : ((max t (1-t))^n)⁻¹ ≤ 2^n := by
  rw [← inv_pow]
  have h : 1 ≤ 2*max t (1-t) := by linarith [le_max_left t (1-t),le_max_right t (1-t)]
  have hp : 0 < max t (1-t) := by linarith
  refine pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ?_ _
  rw [← one_div]
  exact (div_le_iff₀ hp).mpr h

end Planar.LJ
