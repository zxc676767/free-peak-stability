import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Unnormalized Gaussian density and cumulative integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.TG

def G (x : ℝ) := Real.exp (-(x^2)/2)
def K := ∫ x, G x
def H (x : ℝ) := ∫ y in Iic x, G y

theorem G_pos (x : ℝ) : 0 < G x := Real.exp_pos _

theorem G_continuous : Continuous G := by unfold G; fun_prop

theorem G_zero : G 0 = 1 := by simp [G]
theorem G_neg (x : ℝ) : G (-x) = G x := by simp [G]

theorem G_deriv (x : ℝ) : HasDerivAt G (-x * G x) x := by
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  simp [G]
  ring

theorem G_antitone : AntitoneOn G (Ici 0) := by
  intro x hx y _ he
  exact Real.exp_le_exp.mpr (by gcongr; exact hx)

theorem G_limit : Tendsto G atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (f:=fun x : ℝ => -(x^2)/2) ?_
  have h : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (-2*b))] with x hx
  change -2*b ≤ x^2 at hx
  linarith only [hx]

end Planar.TG
