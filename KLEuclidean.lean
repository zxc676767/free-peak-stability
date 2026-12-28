import KLArea
import BGEqual

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

namespace Plane
open Dimension ND
abbrev V := Space 2
variable {S T R : Set V}

def mixed (S T : Set V) := (volume.real (S+T)-volume.real S-volume.real T)/2

theorem pre_add (e : E ≃L[ℝ] V) (S T : Set V) :
    e ⁻¹' (S+T) = (e ⁻¹' S)+(e ⁻¹' T) := by
  ext x
  constructor
  · rintro ⟨u,hu,v,hv,he⟩
    refine ⟨e.symm u,by simpa only [mem_preimage,e.apply_symm_apply],
      e.symm v,by simpa only [mem_preimage,e.apply_symm_apply],e.injective ?_⟩
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
    exact he
  rintro ⟨u,hu,v,hv,rfl⟩
  change e (u+v)∈S+T
  rw [map_add]
  exact Set.add_mem_add hu hv

theorem pre_smul (e : E ≃L[ℝ] V) (S : Set V) (a : ℝ) :
    e ⁻¹' (a • S) = a • (e ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨e.symm u,by simpa only [mem_preimage,e.apply_symm_apply],e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply]
    exact he
  rintro ⟨u,hu,rfl⟩
  change e (a • u) ∈ a • S
  rw [map_smul]
  exact Set.smul_mem_smul_set hu

theorem pre_body (e : E ≃L[ℝ] V) (hS : PR.Solid S) : Body (e ⁻¹' S) := by
  obtain ⟨x,hx⟩ := hS.nonempty
  exact ⟨e.toHomeomorph.isCompact_preimage.mpr hS.compact,
    hS.convex.linear_preimage e.toLinearEquiv.toLinearMap,
    ⟨e.symm x,by simpa only [mem_preimage,e.apply_symm_apply]⟩⟩

theorem coordinates₂ : ∃ e : E ≃L[ℝ] V, MeasurePreserving e volume volume := by
  letI : (volume : Measure E).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  exact coordinates (E:=ℝ×ℝ) (F:=Space 2) (by simp [Space,Module.finrank_prod]) (by simp [Space])

theorem polynomial (hS : PR.Solid S) (hT : PR.Solid T) (ha : 0≤a) (hb : 0≤b) :
    volume.real (a • S+b • T) = a^2*volume.real S+b^2*volume.real T+2*a*b*mixed S T := by
  obtain ⟨e,he⟩ := coordinates₂
  have hv (U : Set V) (h : IsCompact U) : volume.real (e ⁻¹' U) = volume.real U :=
    congrArg ENNReal.toReal (he.measure_preimage h.measurableSet.nullMeasurableSet)
  have h := KL.polynomial (pre_body e hS) (pre_body e hT) ha hb
  rw [← pre_smul,← pre_smul,← pre_add,← pre_add,
    hv _ ((hS.compact.smul a).add (hT.compact.smul b)),hv _ hS.compact,hv _ hT.compact,
    hv _ (hS.compact.add hT.compact)] at h
  rw [h,mixed]
  ring

theorem triple (hS : PR.Solid S) (hT : PR.Solid T) (hR : PR.Solid R) :
    volume.real (S+T+R)+volume.real S+volume.real T+volume.real R=
      volume.real (S+T)+volume.real (S+R)+volume.real (T+R) := by
  obtain ⟨e,he⟩ := coordinates₂
  have hv (U : Set V) (h : IsCompact U) : volume.real (e ⁻¹' U) = volume.real U :=
    congrArg ENNReal.toReal (he.measure_preimage h.measurableSet.nullMeasurableSet)
  have h := KL.triple (pre_body e hS) (pre_body e hT) (pre_body e hR)
  simp only [← pre_add, hv _ hS.compact,hv _ hT.compact,hv _ hR.compact,
    hv _ (hS.compact.add hT.compact),hv _ (hS.compact.add hR.compact),
    hv _ (hT.compact.add hR.compact),hv _ ((hS.compact.add hT.compact).add hR.compact)] at h
  exact h

end Plane

end Planar.KL
