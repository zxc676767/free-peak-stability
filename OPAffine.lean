import OPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


open AffineSubspace
/-- A ball in the affine span, without any lower bound on its dimension. -/
theorem flat_ball (hc : Convex ℝ F) (hn : F.Nonempty) :
    ∃ u∈F, ∃ r>0, ∀ z∈affineSpan ℝ F, dist z u < r → z∈F := by
  haveI : Nonempty F := hn.coe_sort
  obtain ⟨v,hv⟩ := hn
  let u : affineSpan ℝ F := ⟨v,subset_affineSpan _ _ hv⟩
  let L := AffineIsometryEquiv.constVSub ℝ u
  let U := (Subtype.val ⁻¹' F : Set (affineSpan ℝ F))
  have hi : (interior (L.symm ⁻¹' U)).Nonempty := by
    unfold L U
    rw [Convex.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineIsometryEquiv.coe_toAffineEquiv,← comap_span,affineSpan_coe_preimage_eq_top,AffineSubspace.comap_top]
    exact hc.affine_preimage
      ((affineSpan ℝ F).subtype.comp (AffineIsometryEquiv.constVSub ℝ u).symm.toAffineEquiv.toAffineMap)
  have he : (interior U).Nonempty := by
    change (interior (L.symm.toHomeomorph ⁻¹' U)).Nonempty at hi
    rw [← L.symm.toHomeomorph.image_symm,← L.symm.toHomeomorph.symm.image_interior,
      image_nonempty] at hi
    exact hi
  obtain ⟨x,hx⟩ := he
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨x,show x∈U from interior_subset hx,r,hr,fun y hy hd => hb (show (⟨y,hy⟩ : affineSpan ℝ F) ∈ ball x r from hd)⟩

theorem shift_span (hz : z∈F) (hx : x∈F) (hy : y∈F) (t : ℝ) :
    z+t • (x-y) ∈ affineSpan ℝ F := by
  have hh : x-y ∈ (affineSpan ℝ F).direction :=
    vsub_mem_direction (subset_affineSpan _ _ hx) (subset_affineSpan _ _ hy)
  rw [add_comm]
  exact vadd_mem_of_mem_direction ((affineSpan ℝ F).direction.smul_mem t hh)
    (subset_affineSpan _ _ hz)

end Planar.OP
