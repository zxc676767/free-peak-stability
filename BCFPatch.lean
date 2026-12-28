import BCFBase

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCF
open Dimension ND NP NJ BAP
variable {n : ℕ} {ι : Type*} {r t : ℝ}

variable {K : Set (Space (n+1))} {l : ι → Dual (n+1)} {h : ι → ℝ}
  {a x : Space (n+1)} {q : ι → Space (n+1)} {i j : ι}
  {e : ι → NI.Chart n} {z : ι → ℝ}


theorem shrunk (hk : ∀ x, x∈K ↔ ∀ i, l i x ≤ h i) (ha : ∀ i, l i a < h i)
    {q₀ : Space (n+1)} (hq : l i q₀=h i) (hs : ∀ j, j≠i → l j q₀<h j)
    {e₀ : NI.Chart n} (he : ∀ x, (e₀ x).1=l i x)
    (ht : t∈Ioo (0:ℝ) 1) (y : Space n) (hy : y∈t • BBF.shadow K e₀ q₀) :
    q₀+e₀.symm (0,y) ∈ zone l h a i ∩ BBF.uniqueZone l h i := by
  have hx := BBF.shrunk_face_zone l h hk he hq hs ht y hy
  refine ⟨?_,hx⟩
  intro j hj
  have hj' := (hx j hj).2
  refine ⟨?_,hj'⟩
  rw [map_add (l i),hq,←he,e₀.apply_symm_apply,add_zero,sub_self,zero_div]
  exact div_pos (sub_pos.mpr hj') (sub_pos.mpr (ha j))

theorem patch_exists [Finite ι] (hK : PR.Solid K) (hk : ∀ x, x∈K ↔ ∀ i, l i x≤h i)
    (ha : ∀ i, l i a<h i) {q₀ : Space (n+1)} (hq : l i q₀=h i) (hs : ∀ j, j≠i → l j q₀<h j)
    {e₀ : NI.Chart n} {z₀ : ℝ} (hz : 0<z₀) (hj : Jacobian e₀ z₀)
    (he : ∀ x, (e₀ x).1=l i x) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ w : BBF.Patch K (l i), w.q=q₀ ∧ w.e=e₀ ∧ w.z=z₀ ∧ w.region ⊆ zone l h a i ∧
      volume.real w.F=t^n*volume.real (tangential e₀ (face K (l i) (h i))) := by
  let F := t • BBF.shadow K e₀ q₀
  have hmem : q₀∈K := by
    rw [hk]
    intro j
    by_cases hji : j=i
    · exact hji.symm ▸ hq.le
    exact (hs j hji).le
  have hc : IsCompact F := (BBF.shadow_compact hK.compact e₀ q₀).smul t
  have hv : Convex ℝ F := (BBF.shadow_convex hK.convex e₀ q₀).smul t
  have h₀ : 0∈F := ⟨0,BBF.shadow_zero hmem e₀,smul_zero _⟩
  have ho := (zone_open l h a i).inter (BBF.zone_open l h i)
  obtain ⟨d,hd,hw⟩ := BBF.thickening hc ho (shrunk hk ha hq hs he ht)
  have hu : window e₀ F d ⊆ interior (planarZone e₀ (NJ.center K q₀)) :=
    BBF.window_in_zone l h hk he hq (fun x hx => (hw x hx).2)
  have hsup : ∀ x∈K, l i x ≤ l i q₀ := fun x hx => ((hk x).mp hx i).trans_eq hq.symm
  refine ⟨⟨e₀,z₀,d,F,q₀,hz,hd,hj,he,hc,hv,h₀,hmem,hsup,hu⟩,rfl,rfl,rfl,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hw x hx).1
  change volume.real (t • BBF.shadow K e₀ q₀)=_
  rw [NI.smul_volume _ ht.1.le,BBF.shadow_volume,he,hq,tangential_eq he]

end Planar.BCF