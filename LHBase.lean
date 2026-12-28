import LAPositive

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

/-- Allow segments and points as test bodies. -/
structure Body (A : Set (Space 2)) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  nonempty : A.Nonempty

theorem body (hA : PR.Solid A) : Body A :=
  ⟨hA.compact,hA.convex,hA.nonempty⟩

theorem Body.add (hA : Body A) (hB : Body B) : Body (A+B) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  obtain ⟨y,hy⟩ := hB.nonempty
  exact ⟨hA.compact.add hB.compact,hA.convex.add hB.convex,⟨_,Set.add_mem_add hx hy⟩⟩

theorem Body.smul (hA : Body A) (a : ℝ) : Body (a • A) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  exact ⟨hA.compact.smul _,hA.convex.smul _,⟨_,Set.smul_mem_smul_set hx⟩⟩

theorem Body.pre (hA : Body A) (e : KG.E ≃L[ℝ] Space 2) :
    KL.Body (e ⁻¹' A) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  exact ⟨e.toHomeomorph.isCompact_preimage.mpr hA.compact,
    hA.convex.linear_preimage e.toLinearEquiv.toLinearMap,
    ⟨e.symm x,by simpa only [mem_preimage,e.apply_symm_apply]⟩⟩

theorem pull (hA : Body A) (hB : Body B) {e : KG.E ≃L[ℝ] Space 2}
    (he : MeasurePreserving e volume volume) :
    KL.mixed (e ⁻¹' A) (e ⁻¹' B)=mixed A B := by
  have hv (U : Set (Space 2)) (h : IsCompact U) : volume.real (e ⁻¹' U) = volume.real U :=
    congrArg ENNReal.toReal (he.measure_preimage h.measurableSet.nullMeasurableSet)
  rw [KL.mixed,mixed,← pre_add,hv _ (hA.add hB).compact,hv _ hA.compact,hv _ hB.compact]

theorem symm (A B : Set (Space 2)) : mixed A B=mixed B A := by
  rw [mixed,mixed,add_comm A B]
  ring

theorem add (hA : Body A) (hB : Body B) (hC : Body C) :
    mixed (A+B) C=mixed A C+mixed B C := by
  obtain ⟨e,he⟩ := coordinates₂
  rw [← pull (hA.add hB) hC he,pre_add,KL.mixed_add (hA.pre e) (hB.pre e) (hC.pre e),
    pull hA hC he,pull hB hC he]

theorem smul (hA : Body A) (hB : Body B) (ht : 0≤t) : mixed (t • A) B=t*mixed A B := by
  obtain ⟨e,he⟩ := coordinates₂
  rw [← pull (hA.smul t) hB he,pre_smul,KL.mixed_smul (hA.pre e) (hB.pre e) ht,pull hA hB he]

theorem increment (hA : Body A) (hB : Body B) (ht : 0≤t) :
    volume.real (A+t • B)=volume.real A+2*t*mixed A B+t^2*volume.real B := by
  obtain ⟨e,he⟩ := coordinates₂
  have hv (U : Set (Space 2)) (h : IsCompact U) : volume.real (e ⁻¹' U) = volume.real U :=
    congrArg ENNReal.toReal (he.measure_preimage h.measurableSet.nullMeasurableSet)
  have h := KL.polynomial (hA.pre e) (hB.pre e) zero_le_one ht
  rw [one_smul,← pre_smul,← pre_add,← pre_add,hv _ (hA.add (hB.smul _)).compact,
    hv _ hA.compact,hv _ hB.compact,hv _ (hA.add hB).compact] at h
  rw [h,mixed]
  ring

end Planar.LH
