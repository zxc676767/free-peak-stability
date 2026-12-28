import BCHResult
import BCWFan
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


open BCW

theorem hull_derivative (he : Jacobian e z) (hz : 0<z) (hA : IsCompact A) (hv : Convex ℝ A)
    (hF : IsCompact F) (hcv : Convex ℝ F)
    (hu : ∀ x∈A, (e x).2∈F) (hl : ∀ u∈F, e.symm (0,u)∈A)
    (ha : 0<a) (hp : ∃ p, ∀ v∈Icc (-a) a, e.symm (v,p)∈A) :
    HasDerivAt (fun b : ℝ => volume.real (fan A ∩ {x | (e x).1≤b}))
      (volume.real (fan F)/z) 0 := by
  obtain ⟨p,hp⟩ := hp
  have hA₀ : A.Nonempty := ⟨_,hp 0 ⟨neg_nonpos.mpr ha.le,ha.le⟩⟩
  have hF₀ : F.Nonempty := ⟨_,hu _ hA₀.choose_spec⟩
  refine derivative he hz (fan_compact hA hv hA₀) (fan_convex _) (fan_compact hF hcv hF₀)
    ?_ ?_ ha ⟨p,fun v h => base A (hp v h)⟩
  · intro x hx
    obtain ⟨y,hy,t,ht,rfl⟩ := rays hv hA₀ hx
    rw [map_smul,Prod.smul_snd]
    exact shrink (fan_convex F) (tip F) ht (Set.smul_mem_smul_set (base F (hu y hy)))
  intro u h
  obtain ⟨v,hv',t,ht,rfl⟩ := rays hcv hF₀ h
  have he' : e.symm (0,t • v) = t • e.symm (0,v) := by rw [←map_smul];simp
  rw [he']
  exact shrink (fan_convex A) (tip A) ht (Set.smul_mem_smul_set (base A (hl v hv')))

/-- The section of the convex hull of the origin and a prism is the
convex hull of the origin and the prism's base. -/
theorem prism_derivative (he : Jacobian e z) (hz : 0<z)
    (hf : IsCompact F) (hv : Convex ℝ F) (hn : F.Nonempty) (ha : 0<a) :
    HasDerivAt (fun b : ℝ => volume.real
      (convexHull ℝ (insert 0 (window e F a)) ∩ {x | (e x).1≤b}))
      (volume.real (convexHull ℝ (insert 0 F))/z) 0 := by
  have hc : IsCompact (window e F a) := by
    have h : window e F a=e.symm '' (Icc (-a) a ×ˢ F) := by
      ext x
      exact ⟨fun hx => ⟨e x,hx,e.symm_apply_apply x⟩,by
        rintro ⟨y,hy,rfl⟩
        rw [window,mem_preimage,e.apply_symm_apply]
        exact hy⟩
    rw [h]
    exact (isCompact_Icc.prod hf).image e.symm.continuous
  have hvc : Convex ℝ (window e F a) :=
    ((convex_Icc (-a) a).prod hv).linear_preimage e.toLinearEquiv.toLinearMap
  refine hull_derivative he hz hc hvc hf hv (fun _ hx => hx.2) ?_ ha ⟨hn.choose,?_⟩
  · intro u hu
    rw [window,mem_preimage,e.apply_symm_apply]
    exact ⟨⟨neg_nonpos.mpr ha.le,ha.le⟩,hu⟩
  intro v h
  rw [window,mem_preimage,e.apply_symm_apply]
  exact ⟨h,hn.choose_spec⟩

end Planar.BCH
