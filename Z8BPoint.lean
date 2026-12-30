import Z8BScore
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

set_option maxHeartbeats 1200000

theorem exponent :
    Real.exp (-0.032063) ∈ Icc (0.96844556808648754:ℝ) 0.96844556808648755 := by
  have ht := Real.exp_bound (x:=-0.032063) (by norm_num [abs_div,abs_neg]) (by decide : 0 < 9)
  norm_num [abs_div,abs_neg,Finset.sum_range_succ,Nat.factorial] at ht ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  constructor <;> linarith only [hl,hu]

theorem K_upper : K ≤ 2.506628274632 := by
  rw [K_eq,Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [Real.pi_lt_d20]⟩

theorem argument {p : ℝ} (hp : p ∈ Icc (0.96844556808648754:ℝ) 0.96844556808648755) :
    0.15590309217 ≤ (0.032063 - 1 + p) / Real.sqrt (1 - 2*0.032063*p - p^2) := by
  have hp' : 0 ≤ p := by linarith only [hp.1]
  have h₁ := pow_le_pow_left₀ (by norm_num) hp.1 2
  have h₂ := pow_le_pow_left₀ hp' hp.2 2
  have h₃ : 0 < 1 - 2*0.032063*p - p^2 := by linarith only [h₂,hp.2]
  have h₄ : Real.sqrt (1 - 2*0.032063*p - p^2) ≤ 0.003262078252637 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [hp.1,h₁]⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr h₃)]
  linarith only [hp.1,h₄]

end Planar.Z8B
