import BBFArea
import BBFTube
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}


/-- Contract one facet toward its chosen relative interior point. The resulting
compact face admits a prism inside its open zone, even at the marked pole. -/
theorem patch_exists (hn : 1<n+1) (hε : ε∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (i : Side (n+1)) :
    let K := NJ.center (cut (n+1) ε) (mark (n+1) ε)
    ∃ w : Patch K (normal i), w.q = shifted ε i ∧
      w.region ⊆ uniqueZone normal (height ε) i ∧ volume.real w.F/w.z = t^n*mass ε i := by
  let K := NJ.center (cut (n+1) ε) (mark (n+1) ε)
  let q := shifted ε i
  let e := facetChart i
  let F := t • shadow K e q
  have hK := OP.center_body (cut_solid hn hε) (mark (n+1) ε)
  have hk : ∀ x, x∈K ↔ ∀ j, normal j x ≤ height ε j := fun _ => mem_shifted _
  have he : ∀ x, (e x).1=normal i x := facetChart_head i
  have hq : normal i q=height ε i := shifted_eq hn ε i
  have hs : ∀ j, j≠i → normal j q < height ε j := shifted_lt hn hε i
  have hmem : q∈K := by
    rw [hk]
    intro j
    by_cases hj : j=i
    · exact hj.symm ▸ hq.le
    exact (hs j hj).le
  have hc : IsCompact F := (shadow_compact hK.compact e q).smul t
  have hv : Convex ℝ F := (shadow_convex hK.convex e q).smul t
  have h₀ : 0∈F := ⟨0,shadow_zero hmem e,smul_zero _⟩
  have hf : ∀ y∈F, q+e.symm (0,y)∈uniqueZone normal (height ε) i :=
    shrunk_face_zone normal (height ε) hk he hq hs ht
  obtain ⟨a,ha,hw⟩ := thickening hc (zone_open _ _ i) hf
  have hu := window_in_zone normal (height ε) hk he hq hw
  have hsup : ∀ x∈K, normal i x ≤ normal i q := fun x hx => ((hk x).mp hx i).trans_eq hq.symm
  refine ⟨⟨e,1,a,F,q,one_pos,ha,facetChart_jac i,he,hc,hv,h₀,hmem,hsup,hu⟩,rfl,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hw x hx
  change volume.real (t • shadow K e q)/1=t^n*mass ε i
  rw [div_one,NI.smul_volume _ ht.1.le,shifted_area hn hε]

/-- A simultaneous disjoint exhaustion with exact projected measures.
Both orientations are included, and the positive diagonal prism is centered
at the distinguished boundary point. -/
theorem exhaust (hn : 1<n+1) (hε : ε∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    let K := NJ.center (cut (n+1) ε) (mark (n+1) ε)
    ∃ w : ∀ i : Side (n+1), Patch K (normal i), (w (pole (n+1))).q=0 ∧
      Pairwise (Disjoint on fun i => (w i).region) ∧
      ∀ i, volume.real (w i).F/(w i).z=t^n*mass ε i := by
  choose w hq hd hv using patch_exists hn hε ht
  refine ⟨w,(hq _).trans (shifted_pole _ _),?_,hv⟩
  intro i j h
  exact (zone_disjoint normal (height ε) h).mono (hd i) (hd j)

end Planar.BBF