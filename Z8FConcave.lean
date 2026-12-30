import Z7LResult
import PLResult
import MKPrimitive
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


def Mix (g : ℝ → ℝ) : Prop := ∀ {a b : ℝ}, 0 < a → 0 < b → a+b=1 →
  ∀ x y : ℝ, g x^a*g y^b ≤ g (a*x+b*y)

theorem Mix.log (h : Mix g) : ConcaveOn ℝ {x | 0 < g x} (fun x => Real.log (g x)) := by
  have h₁ {x y a b : ℝ} (hx : 0 < g x) (hy : 0 < g y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
      0 < g (a*x+b*y) ∧ a*Real.log (g x)+b*Real.log (g y) ≤ Real.log (g (a*x+b*y)) := by
    rcases ha.eq_or_lt with e|ha
    · rw [←e,zero_add] at he
      simpa [←e,he] using hy
    rcases hb.eq_or_lt with e|hb
    · rw [←e,add_zero] at he
      simpa [←e,he] using hx
    have l := h ha hb he x y
    have hz := (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).trans_le l
    rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy,← Real.exp_add,
      ← Real.le_log_iff_exp_le hz,mul_comm _ a,mul_comm _ b] at l
    exact ⟨hz,l⟩
  exact ⟨fun _ hx _ hy _ _ ha hb he => (h₁ hx hy ha hb he).1,
    fun _ hx _ hy _ _ ha hb he => (h₁ hx hy ha hb he).2⟩

theorem Mix.tangent (h : Mix g) (ht : 0 < g t) (hd : HasDerivAt g r t) (x : ℝ) :
    g x ≤ g t * Real.exp (r*(x-t)/g t) := by
  by_cases hx : 0 < g x
  · rw [← Real.log_le_log_iff hx (mul_pos ht (Real.exp_pos _)),
      Real.log_mul ht.ne' (Real.exp_pos _).ne',Real.log_exp]
    have hl := hd.log ht.ne'
    rcases lt_trichotomy t x with h₁|e|h₁
    · have hh := h.log.slope_le_of_hasDerivAt ht hx h₁ hl
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h₁)] at hh
      rw [mul_div_right_comm]
      exact (sub_le_iff_le_add'.mp hh)
    · simp [e]
    · have hh := h.log.le_slope_of_hasDerivAt hx ht h₁ hl
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h₁)] at hh
      rw [mul_div_right_comm]
      linarith only [hh]
  exact (le_of_not_gt hx).trans (mul_pos ht (Real.exp_pos _)).le

end Planar.Z8F