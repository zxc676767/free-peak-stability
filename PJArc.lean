import PJLine

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

theorem cone_closed (h : facet G p = segment ℝ a b) (hs : IsClosed S) :
    volume.real (NI.cone (facet G p ∩ S)) =
      volume.real (NI.cone (facet G p)) * (LB.unit.map (arc a b)).real S := by
  have ha : a ∈ facet G p := h.symm ▸ left_mem_segment ℝ a b
  have hb : b ∈ facet G p := h.symm ▸ right_mem_segment ℝ a b
  let T := (arc a b ⁻¹' S) ∩ Icc (0:ℝ) 1
  have ht : IsCompact T := isCompact_Icc.inter_left (hs.preimage (arc_cont a b))
  have he : facet G p ∩ S = arc a b '' T := by
    rw [h,← arc_image]
    ext x
    constructor
    · rintro ⟨⟨t,ht',rfl⟩,hx⟩
      exact ⟨t,⟨hx,ht'⟩,rfl⟩
    rintro ⟨t,⟨hx,ht'⟩,rfl⟩
    exact ⟨⟨t,ht',rfl⟩,hx⟩
  have hu : (LB.unit.map (arc a b)).real S = volume.real T := by
    rw [Measure.real,Measure.map_apply (arc_cont a b).measurable hs.measurableSet,
      LB.unit,JW.unit,Measure.restrict_congr_set Ioc_ae_eq_Icc,
      Measure.restrict_apply ((arc_cont a b).measurable hs.measurableSet)]
    rfl
  rw [he,cone_arc ha.2 hb.2 T ht,h,hu]

end Planar.PJ
