import KPFlow
import KPSlab

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

def speedAt (i : Face) (c r : ℝ) (j : Face) :=
  if j=i then r else if j.1 then c else -12

theorem varying (i : Face) (c r : ℝ) (ht : 0<t) (hi : i.1=true → t=1) :
    HasDerivAt (fun δ => volume.real (solid (bounds i (t+c*δ) δ (r*δ))))
      (flux (speedAt i c r)*t^2) 0 := by
  apply first_variation
  · intro j
    by_cases he : j=i
    · simp only [speedAt,bounds,if_pos he]
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul r).const_add (base i))
    simp only [speedAt,bounds,if_neg he]
    cases j.1
    · simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-12)
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add t)
  · exact ht
  intro j
  by_cases h : j=i
  · subst j
    by_cases hj : i.1=true
    · simp [bounds,base,hj,hi hj]
    simp [bounds,base,hj]
  simp [bounds,h]

theorem flux_delta (i : Face) (c r s : ℝ) :
    flux (speedAt i c r) - flux (speedAt i c s) = (r-s)*weight i := by
  rcases i with ⟨h,j⟩
  cases h <;> fin_cases j <;>
    simp [flux,X,Y,Z,speedAt,weight,Warp.Q,Warp.L,Warp.P,A1,A0] <;> ring

end Prism

end Planar.JW.Patch
