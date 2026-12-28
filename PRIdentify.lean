import PRPeakLevel

/-! For the chosen upper semicontinuous representatives, all closed
positive log levels determine the density pointwise. Even the peak
normalization is recovered from unit mass. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND
variable {n : ℕ} {s r : ℝ} {f g : Space n → ℝ}

theorem level_order (hf : Law s f) (hg : Law r g)
    (h : ∀ t > 0, level f t ⊆ level g t) (x : Space n) :
    M g * f x ≤ M f * g x := by
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero]
    exact mul_nonneg hf.M_eq.1.le (hg.nonneg _)
  let t := Real.log (M f / f x)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hx).mpr (hf.M_eq.2 _))
  have hu : M f * Real.exp (-t) = f x := by
    rw [Real.exp_neg,Real.exp_log (div_pos hf.M_eq.1 hx),inv_div,mul_div_cancel₀ _ hf.M_eq.1.ne']
  have hx' : x ∈ level f t := hu.le
  have hx'' : x ∈ level g t := by
    rcases ht.eq_or_lt with e|e
    · rw [← e] at hx' ⊢
      exact (mem_zero hg).mpr fun u hu => h u hu (nested hf hu.le hx')
    exact h _ e hx'
  calc
    M g * f x = M f * (M g * Real.exp (-t)) := by rw [← mul_assoc,mul_comm (M f),mul_assoc,hu]
    _ ≤ M f * g x := mul_le_mul_of_nonneg_left hx'' hf.M_eq.1.le

theorem identify (hf : Law s f) (hg : Law r g) (h : ∀ t > 0, level f t = level g t) :
    f = g := by
  have he : (fun x => M g * f x) = (fun x => M f * g x) := by
    funext x
    exact le_antisymm (level_order hf hg (fun t ht => (h t ht).subset) x)
      (level_order hg hf (fun t ht => (h t ht).symm.subset) x)
  have hm := congrArg (fun F : Space n → ℝ => ∫ x, F x) he
  simp only [integral_const_mul,hf.mass,hg.mass,mul_one] at hm
  funext x
  have e := congrFun he x
  rw [hm] at e
  exact mul_left_cancel₀ hf.M_eq.1.ne' e

end Planar.PR
