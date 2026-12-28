import LHTangent

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
variable {ι : Type*} {L : Filter ι} {F : ι → Space 2 → ℝ} {Z : ι → Space 2}
variable {D G : ι → Set (Space 2)}

abbrev Map₂ := Space 2 ≃L[ℝ] Space 2
variable {M : Map₂}

theorem Body.pull (hA : Body A) (M : Map₂) : Body (M ⁻¹' A) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  exact ⟨M.toHomeomorph.isCompact_preimage.mpr hA.compact,
    hA.convex.linear_preimage M.toLinearEquiv.toLinearMap,
    ⟨M.symm x,by simpa only [mem_preimage,M.apply_symm_apply]⟩⟩

theorem vol_pull (hM : MeasurePreserving M volume volume) (hA : IsCompact A) :
    volume.real (M ⁻¹' A)=volume.real A :=
  congrArg ENNReal.toReal (hM.measure_preimage hA.measurableSet.nullMeasurableSet)

theorem solid_image (hM : MeasurePreserving M volume volume) (hA : PR.Solid A) :
    PR.Solid (M '' A) := by
  have hi := hA.compact.image M.continuous
  have hx := vol_pull hM hi
  rw [preimage_image_eq _ M.injective] at hx
  exact ⟨hi,hA.convex.linear_image M.toLinearEquiv.toLinearMap,hA.pos.trans_eq hx⟩

theorem mixed_pull (hM : MeasurePreserving M volume volume)
    (hA : IsCompact A) (hP : IsCompact P) : mixed A (M ⁻¹' P)=mixed (M '' A) P := by
  have hs : M ⁻¹' ((M '' A)+P) = A+(M ⁻¹' P) := by
    ext x
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,p,hp,he⟩
      refine ⟨u,hu,M.symm p,by simpa only [mem_preimage,M.apply_symm_apply],M.injective ?_⟩
      rw [map_add,M.apply_symm_apply]
      exact he
    rintro ⟨u,hu,p,hp,rfl⟩
    change M (u+p) ∈ M '' A+P
    rw [map_add]
    exact Set.add_mem_add (mem_image_of_mem _ hu) hp
  have hi := hA.image M.continuous
  have hx := vol_pull hM hi
  rw [preimage_image_eq _ M.injective] at hx
  rw [mixed,mixed,← hs,vol_pull hM (hi.add hP),vol_pull hM hP,hx]

theorem Summand.pull (h : Summand K P R) (hM : MeasurePreserving M volume volume)
    (hK : Body K) (hP : Body P) : Summand (M ⁻¹' K) (M ⁻¹' P) R := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨_,hC.pull M,fun A hA => ?_⟩
  rw [mixed_pull hM hA.compact hP.compact,mixed_pull hM hA.compact hC.compact,
    mixed_pull hM hA.compact hK.compact]
  exact hc _ (solid_image hM hA)

end Planar.LH
