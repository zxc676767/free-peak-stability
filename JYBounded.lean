import JYDisplacement

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center
theorem Q_quotient (hs : 0 < 1+(n:ℝ)*s) :
    T s (mu n s) / (1 - s * T s (mu n s)) ≤ (n:ℝ)+1 := by
  have ht : 1 - s * T s (mu n s) = Real.exp (-s * mu n s) := by
    by_cases h : s = 0
    · simp [h]
    rw [T,if_neg h,mul_div_cancel₀ _ h,sub_sub_cancel]
  rw [ht,div_le_iff₀ (Real.exp_pos _)]
  exact Q_bound hs

theorem cutoff_bounded {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hs : ∀ᶠ n : ℕ in atTop, 0 < 1+(n:ℝ)*v n)
    (hF : Tendsto (fun n => TL.F n (v n) (T (v n) (mu n (v n)))) atTop (𝓝 (1/2))) :
    ∀ᶠ n : ℕ in atTop,
      BP.time (v n) (TL.b n (v n) (T (v n) (mu n (v n)))) - mu n (v n) ∈ Icc (0:ℝ) 12 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hs,
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/12)),
    hF.eventually (lt_mem_nhds (by norm_num : (1/4:ℝ)<1/2))] with n hn h h₁ h₂
  exact displacement hn h (le_of_lt h₁) (le_of_lt h₂)

end Planar.JY
