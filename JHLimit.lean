import JHCdf
import HDStirling

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem K_identity : 1 / (TG.K * (1/2)) = Real.sqrt (2/Real.pi) := by
  rw [TG.K_eq,Real.sqrt_mul (by norm_num),Real.sqrt_div (by norm_num)]
  field_simp
  rw [← mul_assoc,Real.mul_self_sqrt (by norm_num)]

theorem stir_eq (n : ℕ) : HD.stir n =
    TG.K * Real.sqrt n * (Real.exp (-n) * (n:ℝ)^n) := by
  have h := HD.scale_exp one_pos n
  simp [HD.decay] at h
  rw [HD.stir,h,show 2*n*Real.pi = 2*Real.pi*n by ring,Real.sqrt_mul (by positivity),
    TG.K_eq]

theorem d_stir (hn : 0 < n) :
    d n / Real.sqrt n = (HD.stir n / n.factorial) / (TG.K * F n n) := by
  have hfac : n.factorial = n*(n-1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  have hk := TG.K_pos
  have hf := F_pos hn
  rw [d_formula hn,stir_eq,hfac,Nat.cast_mul]
  field_simp
  linear_combination -((n:ℝ)^n * Real.exp (-n) * ((n-1).factorial:ℝ) * TG.K * F n n) *
    Real.sq_sqrt (Nat.cast_nonneg n)

theorem d_limit : Tendsto (fun n => d n / Real.sqrt n) atTop (𝓝 (Real.sqrt (2/Real.pi))) := by
  rw [← K_identity]
  apply (HD.stir_limit.div (F_center.const_mul TG.K)
    (mul_pos TG.K_pos (by norm_num)).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (d_stir hn).symm

theorem sqrt_inv : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 0) :=
  (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1

theorem δ_limit : Tendsto δ atTop (𝓝 (2/Real.pi)) := by
  have h := (d_limit.mul sqrt_inv).add (d_limit.pow 2)
  rw [mul_zero,zero_add,Real.sq_sqrt (by positivity)] at h
  apply h.congr'
  filter_upwards with n
  rw [δ,div_mul_div_comm,mul_one,Real.mul_self_sqrt (Nat.cast_nonneg _),div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),← add_div]

end Planar.JH
