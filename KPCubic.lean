import JWVolume
import KMDomain

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

theorem cubic_d {X Y Z : ℝ → ℝ} {x y z : ℝ}
    (hx : HasDerivAt X x 0) (hy : HasDerivAt Y y 0) (hz : HasDerivAt Z z 0)
    (hX : X 0 = t) (hY : Y 0 = t) (hZ : Z 0 = t) :
    HasDerivAt (fun δ => cubic (X δ) (Y δ) (Z δ))
      ((Warp.P*x+Warp.Q*y+A1*z)*t^2) 0 := by
  have h₁ := hx.mul hy
  have h₂ := ((((hy.const_mul a).add (hx.const_mul b)).mul hz).div_const 2)
  have h₃ := ((hz.pow 2).const_mul (a*b)).div_const 3
  have h₄ := ((((hy.pow 2).add ((hy.const_mul b).mul hz)).add
    (((hz.pow 2).const_mul (b^2)).div_const 3)).const_mul k).div_const 2
  convert hz.mul (((h₁.add h₂).add h₃).add h₄) using 1
  simp [hX,hY,hZ,Warp.Q,Warp.L,Warp.P,A1]
  ring

end Prism

end Planar.JW.Patch
