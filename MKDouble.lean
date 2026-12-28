import MKGaps

/-! A double Rolle argument with the exact endpoint contributions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem within_derivative (hd : Dom I) (hf : Regular I f g) (hn : ∀ t ∈ I, 0 ≤ f t)
    (A : Finset ℝ) (ha : InnerNodes I f A) : InnerNodes I g A := by
  intro t ht
  obtain ⟨ht',he⟩ := ha _ ht
  have hm : IsLocalMin f t := by
    filter_upwards [hd.isOpen.mem_nhds ht'] with y hy
    exact he.trans_le (hn y hy)
  exact ⟨ht',hm.hasDerivAt_eq_zero (hf.diff _ ht')⟩

theorem first_gaps (hd : Dom I) (hf : Regular I f g) (hz : f 0 = 0)
    (he : 0 < β → EndZero I f) (A : Finset ℝ) (ha : InnerNodes I f A) :
    ∃ B : Finset ℝ, B.card = A.card + (if 0 < β then 1 else 0) ∧
      InnerNodes I g B ∧ Disjoint A B := by
  have hA : Nodes I f (insert 0 A) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨Or.inl rfl,hz⟩
    exact ⟨Or.inr (ha _ hx).1,(ha _ hx).2⟩
  have h₀ : (0:ℝ) ∉ A := fun h => (hd.pos _ (ha _ h).1).false
  by_cases hβ : 0 < β
  · obtain ⟨B,hc,hb,hdis⟩ := hf.through_end hd (he hβ) _ hA
    rw [Finset.card_insert_of_not_mem h₀] at hc
    exact ⟨B,by rw [if_pos hβ,hc],hb,hdis.mono_left (Finset.subset_insert _ _)⟩
  · obtain ⟨B,hc,hb,hdis,_⟩ := hf.between hd _ (Finset.insert_nonempty _ _) hA
    rw [Finset.card_insert_of_not_mem h₀] at hc
    exact ⟨B,by rw [if_neg hβ]; omega,hb,hdis.mono_left (Finset.subset_insert _ _)⟩

theorem prepend_zero (hd : Dom I) (hz : 0 < α → g 0 = 0)
    (A : Finset ℝ) (ha : InnerNodes I g A) :
    ∃ B : Finset ℝ, B.card = A.card + (if 0 < α then 1 else 0) ∧ Nodes I g B := by
  have hA : Nodes I g A := fun x hx => ⟨Or.inr (ha _ hx).1,(ha _ hx).2⟩
  by_cases hα : 0 < α
  · have h₀ : (0:ℝ) ∉ A := fun h => (hd.pos _ (ha _ h).1).false
    refine ⟨insert 0 A,by rw [if_pos hα,Finset.card_insert_of_not_mem h₀],?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨Or.inl rfl,hz hα⟩
    exact hA _ hx
  exact ⟨A,by rw [if_neg hα,add_zero],hA⟩

theorem rolle_twice (hd : Dom I) (hf : Regular I f g) (hg : Regular I g h)
    (hz : f 0 = 0) (hn : ∀ t ∈ I, 0 ≤ f t) (he : EndZero I g)
    (ha : 0 < α → g 0 = 0) (hb : 0 < β → EndZero I f)
    (A : Finset ℝ) (hA : InnerNodes I f A) :
    ∃ D : Finset ℝ, InnerNodes I h D ∧
      D.card = 2*A.card + (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) := by
  obtain ⟨B,hc,hB,hdis⟩ := first_gaps hd hf hz hb A hA
  have hA' := within_derivative hd hf hn A hA
  have hU : InnerNodes I g (A ∪ B) := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (hA' x) (hB x)
  obtain ⟨C,hc',hC⟩ := prepend_zero hd ha _ hU
  obtain ⟨D,hc'',hD,_⟩ := hg.through_end hd he C hC
  refine ⟨D,hD,?_⟩
  rw [hc'',hc',Finset.card_union_of_disjoint hdis,hc]
  omega

end Planar.MT

