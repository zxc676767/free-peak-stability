import BGRigidity
import PRRigidity

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BG
open ND Dimension
variable {n : ℕ} {A B C : Set (Space n)} {a b r s t : ℝ}

theorem equal_volume (hn : 0 < n) (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (pa : 0 < volume.real A) (ea : 0 < a) (eb : 0 < b) (hab : a+b=1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) (he : volume.real A = volume.real B)
    (hs : volume.real C ≤ volume.real A) :
    ∃ z, B = (fun x => x+z) '' A := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨e,h⟩ := coordinates (E:=Split m) (F:=Space (m+1))
    (by simp [Split,Space,Module.finrank_prod,Nat.add_comm]) (by simp [Space])
  have hv (S : Set (Space (m+1))) (hS : IsCompact S) : volume.real (e ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (h.measure_preimage hS.measurableSet.nullMeasurableSet)
  have hA : PR.Body (e ⁻¹' A) :=
    ⟨e.toHomeomorph.isCompact_preimage.mpr ha,va.linear_preimage e.toLinearEquiv.toLinearMap,
     pa.trans_eq (hv A ha).symm⟩
  have hB : PR.Body (e ⁻¹' B) :=
    ⟨e.toHomeomorph.isCompact_preimage.mpr hb,vb.linear_preimage e.toLinearEquiv.toLinearMap,
     (pa.trans_eq he).trans_eq (hv B hb).symm⟩
  have mix : Mix a b (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' C) := by
    intro x hx y hy
    change e (a • x + b • y) ∈ C
    rw [map_add,map_smul,map_smul]
    exact hm _ hx _ hy
  have eq := split_rigidity (S:=e ⁻¹' C) (PR.cut_rigidity m) hA hB
    (e.toHomeomorph.isCompact_preimage.mpr hc) (vc.linear_preimage e.toLinearEquiv.toLinearMap)
    ea eb hab mix (by rw [hv A ha,hv B hb,he]) (by rw [hv A ha,hv C hc];exact hs)
  refine ⟨e (centroid (e ⁻¹' B) - centroid (e ⁻¹' A)),?_⟩
  have hh := congrArg (fun T => e '' T) eq
  dsimp only at hh
  rw [image_preimage_eq B e.surjective,image_image] at hh
  simp only [map_add] at hh
  refine hh.trans ?_
  have h' := congrArg (fun T => (fun x => x + e (centroid (e ⁻¹' B) - centroid (e ⁻¹' A))) '' T) (image_preimage_eq A e.surjective)
  dsimp only at h'
  rw [image_image] at h'
  exact h'

end Planar.BG
