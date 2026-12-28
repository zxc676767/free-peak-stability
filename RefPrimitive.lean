import RefBase
import RefSplit

/-! Primitive for the new coordinate of the tilted distribution.
The endpoint contributions account for the zero-dimensional base case. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref

variable {r t y s : ℝ} {n : ℕ}

theorem U_deriv (r : ℝ) (ht : 0 < t) :
    HasDerivAt (U r) (-t⁻¹ / r) t :=
  (Real.hasDerivAt_log ht.ne').neg.div_const r

theorem U_one (r : ℝ) : U r 1 = 0 := by simp [U]

theorem U_exp (hr : 0 < r) (y : ℝ) : U r (Real.exp (-r*y)) = y := by
  rw [U,Real.log_exp,neg_mul,neg_neg,mul_div_cancel_left₀ _ hr.ne']

theorem U_lt (hr : 0 < r) (ht : 0 < t) : U r t < y ↔ Real.exp (-r*y) < t := by
  rw [U,div_lt_iff₀ hr, ← Real.lt_log_iff_exp_lt ht]
  constructor <;> intro h <;> linarith

theorem scaled_exp (hr : 0 < r) (he : r = 1+((n:ℝ)+1)*s) (ht : 0 < t) :
    Real.exp (-s*U r t) ^ n * Real.exp (-s*U r t) * t⁻¹ = Real.exp (U r t) := by
  have ht' : -r * U r t = Real.log t := by
    unfold U; field_simp
  have ht'' : t⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
  rw [← pow_succ,← Real.exp_nat_mul,ht'', ← ht',← Real.exp_add]
  congr 1
  rw [Nat.cast_succ]
  linear_combination U r t * he

theorem power_deriv (hr : 0 < r) (he : r = 1+((n:ℝ)+1)*s) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun x => r/((n:ℝ)+1) * (T s y - T s (U r x)) ^ (n+1))
      (Real.exp (U r t) * T s (y-U r t)^n) t := by
  have ha := ((((T_deriv s (U r t)).comp t (U_deriv r ht)).const_sub (T s y)).pow
    (n+1)).const_mul (r/((n:ℝ)+1))
  have hT : T s y - T s (U r t) = Real.exp (-s*U r t) * T s (y-U r t) := by
    have h := T_add s (U r t) (y-U r t)
    rw [add_sub_cancel] at h
    linarith only [h]
  convert ha using 1
  simp only [Function.comp_apply, Nat.cast_succ, Nat.add_sub_cancel, hT,mul_pow]
  rw [← scaled_exp hr he ht]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem tilted_step (hr : 0 < r) (he : r = 1+((n:ℝ)+1)*s) (hy : 0 < y) :
    (∫ t in Ioo (Real.exp (-r*y)) 1, Real.exp (U r t) * T s (y-U r t)^n) =
      r/((n:ℝ)+1) * T s y ^ (n+1) := by
  have hz : Real.exp (-r*y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy.le)
  have hp (x : ℝ) (hx : x ∈ uIcc (Real.exp (-r*y)) 1) : 0 < x :=
    (Real.exp_pos _).trans_le ((uIcc_of_le hz) ▸ hx : x ∈ Icc (Real.exp (-r*y)) 1).1
  have hu : ContinuousOn (U r) (uIcc (Real.exp (-r*y)) 1) :=
    fun x hx => (U_deriv r (hp x hx)).continuousAt.continuousWithinAt
  have hc := (Real.continuous_exp.comp_continuousOn hu).mul (((T_continuous s).comp_continuousOn
    (continuousOn_const.sub hu : ContinuousOn (fun x => y-U r x)
    (uIcc (Real.exp (-r*y)) 1))).pow n)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hz,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => power_deriv hr he (hp x hx) y)
      hc.intervalIntegrable]
  rw [U_one,U_exp hr,T_zero,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero]

end Planar.Ref
