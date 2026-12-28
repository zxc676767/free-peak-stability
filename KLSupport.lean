import KLBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

/-- Compactness and convexity suffice, including segments and singletons. -/
theorem face_exists (hA : IsCompact A) (hc : Convex ℝ A) (hne : A.Nonempty)
    (Y : E →ₗ[ℝ] ℝ) : Nonempty (Face A Y) := by
  let S := Prod.fst '' A
  have hS : IsCompact S := hA.image continuous_fst
  have hF : Convex ℝ S := hc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  obtain ⟨l,hl⟩ := hS.exists_isLeast (hne.image _)
  obtain ⟨r,hr⟩ := hS.exists_isGreatest (hne.image _)
  have hs : S = Icc l r := Subset.antisymm
    (fun x hx => ⟨hl.2 hx,hr.2 hx⟩) (hF.ordConnected.out hl.1 hr.1)
  have hx (w : E) (hw : w∈A) : w.1∈Icc l r := by
    rw [← hs]
    exact mem_image_of_mem _ hw
  have he (x : ℝ) : ∃ z : ℝ,
      (x∉Icc l r → z=0) ∧ (∀ w∈A, w.1=x → Y w≤z) ∧
      (x∈Icc l r → ∃ w∈A, w.1=x ∧ Y w=z) := by
    by_cases hh : x∈Icc l r
    · have hh' : x∈S := hs.symm ▸ hh
      obtain ⟨p,hp,hp'⟩ := hh'
      have h₀ : (A ∩ {w | w.1=x}).Nonempty := ⟨p,hp,hp'⟩
      have hi : IsCompact (A ∩ {w | w.1=x}) := hA.inter_right (isClosed_eq continuous_fst continuous_const)
      obtain ⟨w,⟨hw,hw'⟩,hmax⟩ := hi.exists_isMaxOn h₀
        Y.continuous_of_finiteDimensional.continuousOn
      exact ⟨Y w,fun h => (h hh).elim,fun v hv hv' => hmax ⟨hv,hv'⟩,fun _ => ⟨w,hw,hw',rfl⟩⟩
    exact ⟨0,fun _ => rfl,fun w hw hw' => (hh (hw' ▸ hx w hw)).elim,fun h => (hh h).elim⟩
  choose F hf using he
  refine ⟨l,r,F,?_,hc,hA,hne,hx,fun w hw => (hf _).2.1 w hw rfl,fun x => (hf x).2.2⟩
  apply measurable_of_Ici
  intro y
  let T := A ∩ {w | y≤Y w}
  have ht : IsCompact T := hA.inter_right
    (isClosed_le continuous_const Y.continuous_of_finiteDimensional)
  have hset : F ⁻¹' Ici y = Prod.fst '' T ∪ ((Icc l r)ᶜ ∩ {x | y≤(0:ℝ)}) := by
    ext x
    constructor
    · intro h
      by_cases h' : x∈Icc l r
      · obtain ⟨w,hw,hw',hw''⟩ := (hf x).2.2 h'
        exact Or.inl ⟨w,⟨hw,le_trans (show y≤F x from h) hw''.ge⟩,hw'⟩
      exact Or.inr ⟨h',le_trans (show y≤F x from h) ((hf x).1 h').le⟩
    rintro (⟨w,⟨hw,h₁⟩,h₂⟩|⟨hh,h₁⟩)
    · exact le_trans (show y≤Y w from h₁) ((hf x).2.1 w hw h₂)
    exact le_trans (show y≤0 from h₁) ((hf x).1 hh).ge
  rw [hset]
  exact (ht.image continuous_fst).isClosed.measurableSet.union
    (measurableSet_Icc.compl.inter (isClosed_le continuous_const continuous_const).measurableSet)

end Planar.KL
