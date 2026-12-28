import BBFSurface
import BBFFaces
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}


def posChart : Fin (n+1) ⊕ Unit → NI.Chart n
  | .inl i => coord i
  | .inr _ => diag n

def facetChart (i : Side (n+1)) : NI.Chart n :=
  if i.1 then posChart i.2 else reflect (posChart i.2)

theorem posChart_jac (i : Fin (n+1) ⊕ Unit) : Jacobian (posChart i) 1 := by
  cases i
  · exact coord_jac _
  exact diag_jac _

theorem facetChart_jac (i : Side (n+1)) : Jacobian (facetChart i) 1 := by
  unfold facetChart
  split
  · exact posChart_jac _
  exact reflect_jac (posChart_jac _)

theorem posChart_head (i : Fin (n+1) ⊕ Unit) (x : Space (n+1)) :
    (posChart i x).1 = posNormal i x := by
  cases i
  · rfl
  exact diag_head _

theorem facetChart_head (i : Side (n+1)) (x : Space (n+1)) :
    (facetChart i x).1 = normal i x := by
  unfold facetChart normal
  split
  · exact posChart_head _ _
  change (posChart i.2 (-x)).1 = -posNormal i.2 x
  rw [posChart_head,map_neg]

theorem full_area (hε : ε∈Ioo (0:ℝ) 1) (i : Side (n+1)) :
    volume.real (surface (cut (n+1) ε) (facetChart i) (bound ε i)) = mass ε i := by
  unfold facetChart
  split <;> try rw [reflect_surface]
  all_goals
    obtain ⟨b,i|⟨⟩⟩ := i
    · exact (congrArg volume.real (axis_surface i hε)).trans (axis_area n hε)
    exact (congrArg volume.real (diag_surface n hε)).trans (diagonal_area n hε)

theorem shifted_area (hn : 1<n+1) (hε : ε∈Ioo (0:ℝ) 1) (i : Side (n+1)) :
    volume.real (shadow (NJ.center (cut (n+1) ε) (mark (n+1) ε))
      (facetChart i) (shifted ε i))=mass ε i := by
  rw [shifted,shadow_center,shadow_volume,facetChart_head,focus_eq hn,full_area hε]

end Planar.BBF