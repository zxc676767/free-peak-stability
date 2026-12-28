import MTBase
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Full-line primitives and differentiation of the integrated minimum kernel. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

def headInt (f : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, f t
def tailInt (f : ℝ → ℝ) (x : ℝ) := ∫ t in Ioi x, f t

theorem head_formula (hf : Integrable f) :
    headInt f = fun x => headInt f 0 + ∫ t in (0:ℝ)..x, f t := by
  ext x
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  unfold headInt
  ring

theorem tail_formula (hf : Integrable f) :
    tailInt f = fun x => (∫ t, f t) - headInt f x := by
  ext x
  rw [tailInt,headInt,← intervalIntegral.integral_Iic_add_Ioi
    (b:=x) hf.integrableOn hf.integrableOn,add_sub_cancel_left]

theorem head_cont (hf : Integrable f) : Continuous (headInt f) := by
  rw [head_formula hf]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) 0)

theorem tail_cont (hf : Integrable f) : Continuous (tailInt f) := by
  rw [tail_formula hf]
  exact continuous_const.sub (head_cont hf)

theorem head_deriv (hf : Integrable f) (hc : ContinuousAt f x) :
    HasDerivAt (headInt f) (f x) x := by
  rw [head_formula hf]
  exact (intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _

theorem tail_deriv (hf : Integrable f) (hc : ContinuousAt f x) :
    HasDerivAt (tailInt f) (-f x) x := by
  rw [tail_formula hf]
  exact (head_deriv hf hc).const_sub _

theorem tail_zero (hf : Integrable f) : Tendsto (tailInt f) atTop (𝓝 0) := by
  have hi : Tendsto (headInt f) atTop (𝓝 (∫ t, f t)) := by
    rw [head_formula hf,← intervalIntegral.integral_Iic_add_Ioi
      (b:=0) hf.integrableOn hf.integrableOn]
    exact tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn tendsto_id)
  rw [tail_formula hf]
  simpa only [sub_self] using (tendsto_const_nhds (x:=(∫ t,f t))).sub hi

theorem min_split (hf : Integrable f) (ht : Integrable (fun t => f t*t)) :
    (fun x => ∫ t, f t * min t x) =
      fun x => headInt (fun t => f t*t) x + x * tailInt f x := by
  ext x
  have e : (fun t => f t*min t x) =
      (Iic x).indicator (fun t => f t*t) + (Ioi x).indicator (fun t => x*f t) := by
    ext t
    rcases le_or_gt t x with h|h
    · simp [indicator,h,min_eq_left h,not_lt.mpr h]
    · simp [indicator,h,min_eq_right h.le,not_le.mpr h,mul_comm]
  rw [e,Pi.add_def,integral_add (ht.indicator measurableSet_Iic) ((hf.const_mul x).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi,integral_const_mul]
  rfl

theorem min_deriv (hf : Integrable f) (ht : Integrable (fun t => f t*t)) (hc : ContinuousAt f x) :
    HasDerivAt (fun a => ∫ t, f t * min t a) (tailInt f x) x := by
  rw [min_split hf ht]
  convert (head_deriv ht (hc.mul (continuousAt_id' x))).add
    ((hasDerivAt_id' x).mul (tail_deriv hf hc)) using 1
  ring

end Planar.MT

