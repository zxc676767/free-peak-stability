import OAAE
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

theorem moving [Nontrivial (Space n)] {K : Set (Space n)} {z : Space n} {C : ℕ → Set (Space n)}
    (hK : PR.Solid K) (hz : z∈interior K) (h : ∀ j, PR.Solid (C j))
    (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂σ n, Tendsto (fun j => nu (C j) z ω) atTop (𝓝 (nu K z ω)) := by
  have hi : ∀ᶠ j in atTop, z∈interior (C j) := by
    obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
    filter_upwards [LV.interior_capture hK.compact hK.nonempty h hd
      (isCompact_closedBall _ _) hb] with j hj
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hr) hj)
  let J := prof hK hz
  let H := fun j => if hj : z∈interior (C j) then prof (h j) hj else J
  have hh : LD.closeTo J H := by
    refine hd.congr' ?_
    filter_upwards [hi] with j hj
    unfold H
    rw [dif_pos hj]
    change hausdorffDist K (C j) = hausdorffDist (center K z) (center (C j) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  filter_upwards [LD.normal_ae J,LD.close_radial hh,
    ae_all_iff.mpr (fun j => LD.normal_ae (H j))] with ω hω hr hj
  have ht := LD.contact_tendsto hh hr (fun j => (hj j).1) hω.2
  rw [nu,dif_pos (show PR.Solid K ∧ z∈interior K from ⟨hK,hz⟩)]
  refine ht.congr' ?_
  filter_upwards [hi] with j hu
  simp only [nu,H,dif_pos hu,dif_pos (show PR.Solid (C j) ∧ z∈interior (C j) from ⟨h j,hu⟩)]

end Planar.OA
