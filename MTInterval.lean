import MTCompact

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {D : Set ℝ} {a b : ℝ}

theorem between_interior (hl : IsLeast D a) (hu : IsGreatest D b) (hx : x ∈ interior D) :
    x ∈ Ioo a b := by
  have h := mem_interior_iff_mem_nhds.mp hx
  have h₁ : ∀ᶠ y in 𝓝[<] x, y ∈ D := mem_nhdsWithin_of_mem_nhds h
  have h₂ : ∀ᶠ y in 𝓝[>] x, y ∈ D := mem_nhdsWithin_of_mem_nhds h
  obtain ⟨u,hu',hux⟩ := (h₁.and self_mem_nhdsWithin).exists
  obtain ⟨v,hv,hxv⟩ := (h₂.and self_mem_nhdsWithin).exists
  exact ⟨lt_of_le_of_lt (hl.2 hu') hux,lt_of_lt_of_le hxv (hu.2 hv)⟩

theorem no_gaps (hc : IsCompact D) (hl : IsLeast D a) (hu : IsGreatest D b)
    (hi : (interior D).Nonempty)
    (hb : ∀ x ∈ D, a < x → x < b → x ∈ interior D) : D = Icc a b := by
  obtain ⟨x,hx⟩ := hi
  have he : Ioo a b ⊆ interior D := by
    apply isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior hc.isClosed.isOpen_compl
    · exact disjoint_left.mpr fun _ hy hn => hn (interior_subset hy)
    · intro t ht
      by_cases e : t ∈ D
      · exact Or.inl (hb _ e ht.1 ht.2)
      exact Or.inr e
    exact ⟨x,between_interior hl hu hx,hx⟩
  refine Subset.antisymm (fun _ hy => ⟨hl.2 hy,hu.2 hy⟩) ?_
  rintro t ⟨ht,ht'⟩
  rcases ht.eq_or_lt with rfl|h
  · exact hl.1
  rcases ht'.eq_or_lt with rfl|h'
  · exact hu.1
  exact interior_subset (he ⟨h,h'⟩)

end Planar.MT
