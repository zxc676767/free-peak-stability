import Z7PCert
import Z7DMoments
import Z7DWeights
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

variable {D : ℝ}

/-- Every nonempty prefix of one block has precisely the requested information variance.
The source, the map and the coordinate parameters are fixed before selecting the prefix. -/
theorem full_cert (h : Good c D) (hm : 0 < m) (hk : k ≤ m) :
    let γ := gam c
    let d := rad D m
    let w := wt c γ d m
    JP.Cert (part c γ d w k) (centeredLaw c γ d w k)
      (c^2*((k:ℝ)+1)) (latA c γ d k+2*budget w k) := by
  dsimp only
  have ha := part_cert h.hc h.hγ (h.rad_pos hm).le (h.curvature hm hk)
    (h.wt_pos hm) (fun i _ => h.wt_le hm i) (lat_moments h.hc.2 (h.rad_pos hm).le _ k)
  rw [variance_eq _ _ _ hk] at ha
  exact ha

end Planar.Z7P
