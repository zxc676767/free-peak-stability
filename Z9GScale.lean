import Z9GCdf
import HDStirling
import TZSlope
import Z8BOutside
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}

open Stirling

def c (n : ℕ) := cut n n
def L (n : ℕ) := cut n (n-1/3)

theorem c_eq (hn : 0 < n) : c n = 1/(Real.sqrt 2 * stirlingSeq n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : Real.exp (-(n:ℝ)) = (Real.exp 1 ^ n)⁻¹ := by
    rw [Real.exp_neg,←Real.exp_nat_mul,mul_one]
  rw [c,cut,HD.w,he,stirlingSeq,Real.sqrt_mul (by positivity),div_pow]
  field_simp
  ring

theorem c_pos (hn : 0 < n) : 0 < c n := by
  unfold c cut HD.w
  positivity

theorem stir_mono (hn : 0 < n) (hm : n ≤ m) : stirlingSeq m ≤ stirlingSeq n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans_le hm).ne'
  exact stirlingSeq'_antitone (Nat.le_of_succ_le_succ hm)

theorem c_mono (hn : 0 < n) (hm : n ≤ m) : c n ≤ c m := by
  rw [c_eq hn,c_eq (hn.trans_le hm)]
  have h : 0 < stirlingSeq m := by unfold stirlingSeq; have := hn.trans_le hm; positivity
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (stir_mono hn hm) (by positivity))

theorem c_cap (hn : 0 < n) : c n ≤ 0.4 := by
  have h : Real.sqrt Real.pi ≤ stirlingSeq n := by
    apply le_of_tendsto tendsto_stirlingSeq_sqrt_pi
    exact (eventually_ge_atTop n).mono fun _ hm => stir_mono hn hm
  rw [c_eq hn]
  apply le_trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)))
  rw [← Real.sqrt_mul (by norm_num),← TG.K_eq,div_le_iff₀ TG.K_pos]
  linarith only [Z8B.K_low]

def loss (x : ℝ) := x*(Real.log (x-1/3)-Real.log x)

theorem loss_mono (hx : 1 ≤ x) (hxy : x ≤ y) : loss x ≤ loss y := by
  have hd (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt loss (Real.log ((z-1/3)/z)+(1/3)/(z-1/3)) z := by
    have h := hx.trans hz.1
    have h₁ : 0 < z := by linarith
    have h₂ : 0 < z-1/3 := by linarith
    have hi := hasDerivAt_id' z
    rw [Real.log_div h₂.ne' h₁.ne']
    convert hi.mul (((hi.sub_const (1/3:ℝ)).log h₂.ne').sub (hi.log h₁.ne')) using 1
    generalize (1/3:ℝ) = c at *
    field_simp [h₁.ne',h₂.ne']
    ring
  obtain ⟨z,hz,he⟩ := TZ.mvt hxy hd
  have h := hx.trans hz.1
  have h₁ : 0 < z := by linarith
  have h₂ : 0 < z-1/3 := by linarith
  have he' := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [show z/(z-1/3) = ((z-1/3)/z)⁻¹ by rw [inv_div],Real.log_inv, inv_div,
    show z/(z-1/3)-1 = (1/3)/(z-1/3) by
      rw [div_sub_one h₂.ne',sub_sub_cancel]] at he'
  rw [←sub_nonneg,he]
  exact mul_nonneg (by linarith only [he']) (sub_nonneg.mpr hxy)

theorem L_eq (hn : 0 < n) : L n = c n * Real.exp (1/3 + loss n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < (n:ℝ) := by positivity
  have hp : 0 < (n:ℝ)-1/3 := by linarith
  rw [L,c,cut,cut,HD.w,HD.w,loss,← Real.log_div hp.ne' h.ne',Real.exp_add,Real.exp_nat_mul,Real.exp_log (div_pos hp h),
    div_pow,show -((n:ℝ)-1/3) = -(n:ℝ)+1/3 by ring,Real.exp_add]
  field_simp
  ring

theorem L_mono (hn : 0 < n) (hm : n ≤ m) : L n ≤ L m := by
  rw [L_eq hn,L_eq (hn.trans_le hm)]
  exact mul_le_mul (c_mono hn hm)
    (Real.exp_le_exp.mpr (add_le_add le_rfl (loss_mono (by exact_mod_cast hn)
      (by exact_mod_cast hm)))) (Real.exp_pos _).le (c_pos (hn.trans_le hm)).le

end Planar.Z9G