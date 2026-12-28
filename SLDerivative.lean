import CenterOrder
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.SL

/-! The monotone right derivative determines the second derivative measure
of a finite convex function. We only need equality Lebesgue-a.e. with the
right-continuous version. -/
variable {φ : ℝ → ℝ} {x y : ℝ}

def rd (φ : ℝ → ℝ) (x : ℝ) := derivWithin φ (Ioi x) x

theorem mono_rd (h : ConvexOn ℝ univ φ) : Monotone (rd φ) := by
  intro x y hxy
  exact h.monotoneOn_rightDeriv (by simp) (by simp) hxy

def gradient (h : ConvexOn ℝ univ φ) := (mono_rd h).stieltjesFunction

theorem gradient_strict (h : StrictConvexOn ℝ univ φ) :
    StrictMono (gradient h.convexOn) := by
  intro x y hxy
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have hm := mono_rd h.convexOn
  change Function.rightLim (rd φ) x < Function.rightLim (rd φ) y
  calc
    _ ≤ rd φ z := hm.rightLim_le hxz
    _ < slope φ z y := h.rightDeriv_lt_slope (mem_univ _) (mem_univ _) hzy
      (h.convexOn.differentiableWithinAt_Ioi_of_mem_interior (by simp))
    _ ≤ derivWithin φ (Iio y) y :=
      h.convexOn.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) hzy
    _ ≤ rd φ y := h.convexOn.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
    _ ≤ _ := hm.le_rightLim le_rfl

theorem gradient_integral (h : ConvexOn ℝ univ φ) (hxy : x ≤ y) :
    (∫ t in Ioc x y, gradient h t) = φ y - φ x := by
  have hco : ContinuousOn φ univ := by simpa using h.continuousOn_interior
  have hm := mono_rd h
  have hae : ∀ᵐ t : ℝ, ContinuousAt (rd φ) t :=
    ae_iff.mpr (hm.countable_not_continuousAt.measure_zero _)
  rw [← intervalIntegral.integral_of_le hxy]
  refine (intervalIntegral.integral_congr_ae (g:=rd φ) ?_).trans ?_
  · filter_upwards [hae] with t ht _
    exact hm.continuousWithinAt_Ioi_iff_rightLim_eq.mp ht.continuousWithinAt
  · apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
      (hco.mono (subset_univ _)) _ hm.intervalIntegrable
    intro t _
    exact h.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

end Planar.SL

