import KMDomain

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

def loss (γ η : ℝ) (z : E) (F : Set E) (t : ℝ) (x : E) :=
  pdf 2 t * (t/γ) * charge ((model γ η t).indicator (fun _ => (1:ℝ)) (γ • z + t • x) -
    F.indicator (fun _ => (1:ℝ)) x)


end Planar.JW.Patch
