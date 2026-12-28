import CenterModelLaw

/-! Centered exponential moments of the reference law in Remark 8.3.
Each factor is obtained by integrating the corresponding power on the
open unit interval. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Center
variable {n : ℕ} {s α r : ℝ}

theorem exponential_factor (hr : 0 < r) (ha : α < r) :
    (∫ t, Real.exp (α * (-Real.log t / r)) ∂unitM) = r / (r-α) := by
  have hp : -1 < -α/r := (lt_div_iff₀ hr).mpr (by linarith)
  have e : (∫ t, Real.exp (α * (-Real.log t / r)) ∂unitM) =
      ∫ t in Ioo (0:ℝ) 1, t^(-α/r) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [Real.rpow_def_of_pos ht.1]
    congr 1
    ring
  have h₁ : 0 < -α/r+1 := by linarith
  have h₂ : 0 < r-α := sub_pos.mpr ha
  rw [e,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hp),Real.one_rpow,Real.zero_rpow h₁.ne',sub_zero]
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  field_simp
  ring

theorem W_moment (n : ℕ) (hs : 0 < s) (ha : α < 1+s) :
    (∫ x, Real.exp (α * W n s x) ∂cube n) =
      ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  let f := fun (i : Fin n) (t : ℝ) => Real.exp (α * (-Real.log t / rate s i))
  have e (x : Fin n → ℝ) : Real.exp (α * W n s x) = ∏ i, f i (x i) := by
    rw [W,Finset.mul_sum,Real.exp_sum]
  simp_rw [e]
  rw [cube_product,← Nat.Ico_succ_right,Finset.prod_Ico_eq_prod_range,Nat.succ_sub_one,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  unfold f
  rw [exponential_factor (rate_pos hs i) (ha.trans_le (rate_lower hs i)),
    rate,Nat.cast_add,Nat.cast_one,add_comm 1 (i:ℝ)]

theorem centered_moment (n : ℕ) (hs : 0 < s) (ha : α < 1+s) :
    (∫ x, Real.exp (α*(W n s x-mu n s)) ∂cube n) =
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  have he (x : Fin n → ℝ) : Real.exp (α*(W n s x-mu n s)) =
      Real.exp (-α*mu n s) * Real.exp (α * W n s x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  rw [integral_const_mul,W_moment n hs ha]

theorem centered_integrable (n : ℕ) (hs : 0 < s) (ha : α < 1+s) :
    Integrable (fun x => Real.exp (α*(W n s x-mu n s))) (cube n) := by
  by_contra h
  have e := centered_moment n hs ha
  rw [integral_undef h] at e
  apply (ne_of_lt _ : (0:ℝ) ≠ _) e
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos ?_)
  intro j hj
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  exact div_pos (by positivity) (by linarith only [ha,mul_le_mul_of_nonneg_right h1 hs.le])

end Planar.Center
