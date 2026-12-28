import KPCut

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ t c r : ℝ}

namespace Prism

def bounds (i : Face) (T δ ε : ℝ) (j : Face) :=
  if j = i then base i+ε else if j.1 then T else -12*δ

theorem mem_solid (i : Face) (T δ ε : ℝ) (x : E) :
    x ∈ solid (bounds i T δ ε) ↔ outer i x ≤ base i+ε ∧
      ∀ j, j ≠ i → outer j x ≤ (if j.1 then T else -12*δ) := by
  constructor
  · intro h
    exact ⟨by simpa [bounds] using h i,fun j hj => by simpa [bounds,hj] using h j⟩
  rintro ⟨hi,hj⟩ j
  by_cases h : j=i
  · simpa [bounds,h] using hi
  simpa [bounds,h] using hj j h

theorem slab_eq (i : Face) (T δ : ℝ) :
    slab i T δ = solid (bounds i T δ δ) \ solid (bounds i T δ (-δ)) := by
  ext x
  simp only [slab,mem_setOf_eq,mem_diff,mem_solid,← sub_eq_add_neg]
  constructor
  · rintro ⟨h,h',hj⟩
    exact ⟨⟨h',hj⟩,fun hn => (not_le.mpr h) hn.1⟩
  rintro ⟨⟨h,hj⟩,hn⟩
  exact ⟨lt_of_not_ge (fun he => hn ⟨he,hj⟩),h,hj⟩

theorem slab_volume (i : Face) (T : ℝ) (hδ : 0 ≤ δ) :
    volume.real (slab i T δ) =
      volume.real (solid (bounds i T δ δ)) - volume.real (solid (bounds i T δ (-δ))) := by
  rw [slab_eq]
  refine measureReal_diff ?_ (measurable _) (finite _)
  intro x hx
  rw [mem_solid] at hx ⊢
  exact ⟨hx.1.trans (add_le_add le_rfl (neg_le_self hδ)),hx.2⟩

theorem slab_fin (i : Face) (T δ : ℝ) : volume (slab i T δ) ≠ ∞ := by
  rw [slab_eq]
  exact measure_ne_top_of_subset diff_subset (finite _)

theorem slab_meas (i : Face) (T δ : ℝ) : MeasurableSet (slab i T δ) := by
  rw [slab_eq]
  exact (measurable _).diff (measurable _)

end Prism

theorem region_finite (i : Face) (α δ : ℝ) : volume (region i α δ) ≠ ∞ := by
  unfold region
  split
  · exact Prism.slab_fin _ _ _
  exact measure_ne_top_of_subset diff_subset (Prism.slab_fin _ _ _)

end Planar.JW.Patch
