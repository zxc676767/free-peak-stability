import HPPlaneArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
def tail3 (x : ℝ) := (6 + 6*x + 3*x^2 + x^3) * exp (-x)
def tail2 (x : ℝ) := (2 + 2*x + x^2) * exp (-x)
def mass3 (x : ℝ) := x^3*exp (-x)/3
def mass2 (x : ℝ) := x^2*exp (-x)

theorem dtail3 (x : ℝ) : HasDerivAt tail3 (-(x^3)*exp (-x)) x := by
  have h := (((((hasDerivAt_id' x).const_mul 6).const_add 6).add
    (((hasDerivAt_id' x).pow 2).const_mul 3)).add ((hasDerivAt_id' x).pow 3)).mul
      (hasDerivAt_id' x).neg.exp
  convert h using 1
  ring

theorem dtail2 (x : ℝ) : HasDerivAt tail2 (-(x^2)*exp (-x)) x := by
  have h := ((((hasDerivAt_id' x).const_mul 2).const_add 2).add
    ((hasDerivAt_id' x).pow 2)).mul (hasDerivAt_id' x).neg.exp
  convert h using 1
  ring

theorem tail3_anti : AntitoneOn tail3 (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (dtail3 x).continuousAt.continuousWithinAt)
    (fun x _ => (dtail3 x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(dtail3 x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by simpa using pow_nonneg hx0 3) (exp_pos _).le

theorem tail2_anti : AntitoneOn tail2 (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (dtail2 x).continuousAt.continuousWithinAt)
    (fun x _ => (dtail2 x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(dtail2 x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by simpa using sq_nonneg x) (exp_pos _).le

theorem etest (x : ℝ) : exp (4*x) = exp x ^ 4 := by
  simpa using Real.exp_nat_mul x 4

end Planar.Warp
