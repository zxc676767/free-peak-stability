import QBKind

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k t : ℕ}


def fiber (f : Fin t → Fin 3) (j : Fin 3) := {x // f x = j}

instance (f : Fin t → Fin 3) (j : Fin 3) : Fintype (fiber f j) := by
  unfold fiber;infer_instance

def combine (f : Fin t → Fin 3) :
    (fiber f 0 ⊕ (fiber f 1 ⊕ fiber f 2)) → Fin t
  | .inl x => x.val
  | .inr (.inl x) => x.val
  | .inr (.inr x) => x.val

theorem combine_bijective (f : Fin t → Fin 3) : Function.Bijective (combine f) := by
  constructor
  · rintro (⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx⟩) (⟨y,hy⟩ | ⟨y,hy⟩ | ⟨y,hy⟩) hxy <;>
      change x = y at hxy <;> subst y <;> first | rfl | (rw [hx] at hy; contradiction)
  intro x
  have hcase : f x = 0 ∨ f x = 1 ∨ f x = 2 := by omega
  rcases hcase with h|h|h
  · exact ⟨.inl ⟨x,h⟩,rfl⟩
  · exact ⟨.inr (.inl ⟨x,h⟩),rfl⟩
  exact ⟨.inr (.inr ⟨x,h⟩),rfl⟩

theorem card_fiber (f : Fin t → Fin 3) (j : Fin 3) :
    Fintype.card (fiber f j) = (∑ i : Fin t, if f i = j then 1 else 0) := by
  unfold fiber
  rw [Fintype.card_subtype,Finset.card_filter]

theorem sum_fiber (f : Fin t → Fin 3) :
    Fintype.card (fiber f 0)+(Fintype.card (fiber f 1)+Fintype.card (fiber f 2)) = t := by
  have hc := Fintype.card_congr (Equiv.ofBijective (combine f) (combine_bijective f))
  rwa [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at hc

end Planar.QB
