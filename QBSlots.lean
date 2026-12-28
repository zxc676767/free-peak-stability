import QBSplit

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k t : ℕ}


theorem Rate.slots (h : Rate r β) (ht : 0 < t) (ht' : t ≤ r*N) :
    ∃ p : (Fin (groups r t) ⊕
              (Fin (Epartial r β N t) ⊕ Fin (t - groups r t - Epartial r β N t))) ≃ Fin t,
      (∀ i, kind r β N (p (.inl i)) = 0) ∧
      (∀ i, kind r β N (p (.inr (.inl i))) = 1) ∧
      (∀ i, kind r β N (p (.inr (.inr i))) = 2) ∧
      (∀ i, (i : Fin (groups r t)).val = 0 → (p (.inl i)).val = 0) := by
  let f : Fin t → Fin 3 := fun i => kind r β N i
  obtain ⟨ha,hb⟩ := h.count_kinds ht'
  have h₀ : Fintype.card (fiber f 0) = groups r t := (card_fiber f 0).trans ha
  have h₁ : Fintype.card (fiber f 1) = Epartial r β N t := (card_fiber f 1).trans hb
  have h₂ : Fintype.card (fiber f 2) = t - groups r t - Epartial r β N t := by
    have := sum_fiber f
    omega
  let i₀ : Fin (groups r t) := ⟨0,groups_pos (lt_trans (by decide) h.r_large) ht⟩
  let j₀ : fiber f 0 := ⟨⟨0,ht⟩,kind_zero _ _ _⟩
  let g := Fintype.equivFinOfCardEq h₀
  let g₀ := (Equiv.swap i₀ (g j₀)).trans g.symm
  let g₁ := (Fintype.equivFinOfCardEq h₁).symm
  let g₂ := (Fintype.equivFinOfCardEq h₂).symm
  let p := (Equiv.sumCongr g₀ (Equiv.sumCongr g₁ g₂)).trans
    (Equiv.ofBijective (combine f) (combine_bijective f))
  refine ⟨p,fun i => (g₀ i).property,fun i => (g₁ i).property,fun i => (g₂ i).property,?_⟩
  intro i hi
  have hi' : i = i₀ := Fin.ext hi
  change (g₀ i).val.val = 0
  rw [hi',show g₀ i₀ = j₀ by simp [g₀]]

end Planar.QB
