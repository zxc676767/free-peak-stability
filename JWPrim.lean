import HWExample
import HBLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def area (u v z : ℝ) := (u+a*z)*(v+b*z)+k*(v+b*z)^2/2

def cubic (u v w : ℝ) := w*(u*v+(a*v+b*u)*w/2+a*b*w^2/3+
  k*(v^2+b*v*w+b^2*w^2/3)/2)

theorem inner_integral (u v z : ℝ) (hv : 0 ≤ v+b*z) :
    (∫ y in Icc 0 (v+b*z), u+a*z+k*y) = area u v z := by
  have hd (y : ℝ) : HasDerivAt (fun x : ℝ => (u+a*z)*x+k*x^2/2) (u+a*z+k*y) y := by
    convert ((hasDerivAt_id' y).const_mul (u+a*z)).add
      ((((hasDerivAt_id' y).pow 2).const_mul k).div_const 2) using 1
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun y : ℝ => u+a*z+k*y) by fun_prop).intervalIntegrable _ _)]
  unfold area
  ring

theorem outer_integral (u v : ℝ) (hw : 0 ≤ w) :
    (∫ z in Icc 0 w, area u v z) = cubic u v w := by
  have hd (z : ℝ) : HasDerivAt (fun t : ℝ =>
      (u*v+k*v^2/2)*t+(a*v+b*u+k*b*v)*t^2/2+(a*b+k*b^2/2)*t^3/3)
      (area u v z) z := by
    have hl := hasDerivAt_id' z
    convert ((hl.const_mul (u*v+k*v^2/2)).add
      (((hl.pow 2).const_mul (a*v+b*u+k*b*v)).div_const 2)).add
      (((hl.pow 3).const_mul (a*b+k*b^2/2)).div_const 3) using 1
    unfold area
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hw,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      ((show Continuous (area u v) by unfold area;fun_prop).intervalIntegrable _ _)]
  unfold cubic
  ring
end Planar.JW
