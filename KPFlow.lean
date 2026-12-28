import KPCut
import KPCubic

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

def flux (v : Face → ℝ) := Warp.P*X v+Warp.Q*Y v+A1*Z v

/-- First variation with all six support numbers allowed to vary independently. -/
theorem first_variation {f : ℝ → Face → ℝ} {v : Face → ℝ}
    (h : ∀ j, HasDerivAt (fun δ => f δ j) (v j) 0)
    (ht : 0 < t) (h₀ : ∀ j, f 0 j = if j.1 then t else 0) :
    HasDerivAt (fun δ => volume.real (solid (f δ))) (flux v*t^2) 0 := by
  have hx : HasDerivAt (fun δ => X (f δ)) (X v) 0 :=
    ((((h (true,2)).add (h (false,2))).sub
      ((h (false,0)).const_mul a)).sub ((h (false,1)).const_mul k))
  have hy : HasDerivAt (fun δ => Y (f δ)) (Y v) 0 :=
    (((h (true,1)).add (h (false,1))).sub ((h (false,0)).const_mul b))
  have hz : HasDerivAt (fun δ => Z (f δ)) (Z v) 0 :=
    (h (true,0)).add (h (false,0))
  have hX : X (f 0) = t := by simp [X,h₀]
  have hY : Y (f 0) = t := by simp [Y,h₀]
  have hZ : Z (f 0) = t := by simp [Z,h₀]
  apply (cubic_d hx hy hz hX hY hZ).congr_of_eventuallyEq
  have hh := hy.continuousAt.add (hz.continuousAt.const_mul b)
  have ha : 0 < Y (f 0)+b*Z (f 0) := by rw [hY,hZ,b]; linarith only [ht]
  filter_upwards [hx.continuousAt.eventually (lt_mem_nhds (hX.symm ▸ ht)),
    hh.eventually (lt_mem_nhds ha),hz.continuousAt.eventually (lt_mem_nhds (hZ.symm ▸ ht))]
    with δ hx' hy' hz'
  exact formula hx'.le hy'.le hz'.le

end Prism

end Planar.JW.Patch
