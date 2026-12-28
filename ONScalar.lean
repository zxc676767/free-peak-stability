import NIBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

theorem between [Finite ι] (f : ι → ℝ) (U V : Set ι)
    (h : ∀ i∈U, ∀ j∈V, f i≤f j) : ∃ x : ℝ, (∀ i∈U, f i≤x) ∧ ∀ i∈V, x≤f i := by
  by_cases he : (f '' U).Nonempty
  · refine ⟨sSup (f '' U),fun i hi => le_csSup (Set.toFinite _ |>.image f).bddAbove
      (mem_image_of_mem f hi),fun j hj => csSup_le he ?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi j hj
  refine ⟨sInf (f '' V),fun i hi => (he ⟨_,mem_image_of_mem f hi⟩).elim,fun j hj =>
    csInf_le (Set.toFinite _ |>.image f).bddBelow (mem_image_of_mem f hj)⟩

abbrev Elim (d : ι → ℝ) :=
  {i // d i=0} ⊕ {p : ι × ι // 0<d p.1 ∧ d p.2<0}

def combine (d c : ι → ℝ) : Elim d → ℝ :=
  Sum.elim (fun i => c i) (fun p => c p.val.1/d p.val.1-c p.val.2/d p.val.2)

theorem scalar [Finite ι] (d c : ι → ℝ) :
    (∃ t : ℝ, ∀ i, c i≤d i*t) ↔ ∀ p, combine d c p≤0 := by
  constructor
  · rintro ⟨t,ht⟩ (i|p)
    · simpa [combine,i.2] using ht i
    have h₁ : c p.val.1/d p.val.1≤t := (div_le_iff₀' p.2.1).mpr (ht _)
    have h₂ : t≤c p.val.2/d p.val.2 := (le_div_iff_of_neg p.2.2).mpr (by rw [mul_comm];exact ht _)
    exact sub_nonpos.mpr (h₁.trans h₂)
  intro hc
  obtain ⟨t,hl,hu⟩ := between (fun i => c i/d i) {i | 0<d i} {j | d j<0}
    (fun i hi j hj => sub_nonpos.mp (hc (.inr ⟨(i,j),hi,hj⟩)))
  refine ⟨t,fun i => ?_⟩
  rcases lt_trichotomy (d i) 0 with he|he|he
  · rw [mul_comm]
    exact (le_div_iff_of_neg he).mp (hu i he)
  · rw [he,zero_mul]
    exact hc (.inl ⟨i,he⟩)
  exact (div_le_iff₀' he).mp (hl i he)

end Planar.ON
