import HDGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Stirling comparison with all constants retained. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD

def stir (n : ℕ) := Real.sqrt (2 * n * Real.pi) * ((n:ℝ) / Real.exp 1) ^ n
def decay (x : ℝ) := x-1-Real.log x
def scale (x : ℝ) (n : ℕ) := x/Real.sqrt (2*Real.pi) * (n:ℝ)^(1/2:ℝ) *
  Real.exp (-decay x * (n:ℝ))

variable {x : ℝ} {n : ℕ}

theorem stir_limit :
    Tendsto (fun n => stir n / (n.factorial:ℝ)) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one (v:=fun n : ℕ => (n.factorial:ℝ))
    (Eventually.of_forall fun n => (by positivity : (n.factorial:ℝ) ≠ 0))).mp
      Stirling.factorial_isEquivalent_stirling.symm

theorem scale_pos (hx : 0 < x) (hn : 0 < n) : 0 < scale x n := by
  unfold scale
  positivity

theorem stir_pos (hn : 0 < n) : 0 < stir n := by unfold stir; positivity

theorem decay_pos (hx : x ∈ Ioo (0:ℝ) 1) : 0 < decay x :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos hx.1 hx.2.ne)

theorem scale_zero (hx : x ∈ Ioo (0:ℝ) 1) : Tendsto (scale x) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) _ (decay_pos hx)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (x/Real.sqrt (2*Real.pi))
  simpa only [Function.comp_apply,← mul_assoc,mul_zero,scale] using ht

theorem scale_exp (hx : 0 < x) (n : ℕ) :
    Real.exp (-decay x * (n:ℝ)) * ((n:ℝ)/Real.exp 1)^n =
      Real.exp (-(x*n)) * (x*(n:ℝ))^n := by
  rw [show -decay x * (n:ℝ) = -(x*n)+(n:ℝ)*(Real.log x+1) by unfold decay;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_add,Real.exp_log hx,mul_assoc,← mul_pow,
    show x*Real.exp 1*((n:ℝ)/Real.exp 1) = x*n by field_simp; ring]

theorem scale_identity (hx : 0 < x) (n : ℕ) :
    scale x n * stir n = w (n+1) (x*n) := by
  have he : Real.sqrt (2*n*Real.pi) = Real.sqrt (2*Real.pi) * Real.sqrt n := by
    rw [show 2*n*Real.pi = 2*Real.pi*n by ring,Real.sqrt_mul (by positivity)]
  rw [scale,stir,← Real.sqrt_eq_rpow,he,
    mul_mul_mul_comm (_ * Real.sqrt n) (Real.exp _) (_ * Real.sqrt n),
    scale_exp hx, mul_mul_mul_comm (x/_) (Real.sqrt n),
    div_mul_cancel₀ _ (by positivity : Real.sqrt (2*Real.pi) ≠ 0),
    Real.mul_self_sqrt (Nat.cast_nonneg n),w,pow_succ]
  ring

end Planar.HD
