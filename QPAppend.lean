import QPSequence

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {F₀ : Vec (B r j) → Vec (B r j)} {U₀ : Vec (B r j) → ℝ}

def glue (F : Vec n → Vec n) (G : Vec t → Vec t) : Vec (n+t) → Vec (n+t) :=
  (cut n t).symm ∘ Prod.map F G ∘ cut n t

theorem Prefix.append (h : Prefix r β (B r j) F₀ U₀ v a)
    (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ r*N j)
    {W : Vec t → ℝ} (g : Spec (raw t) (segment r β (N j) ht) W w b) :
    Prefix r β (B r j + t) (glue F₀ (segment r β (N j) ht))
      ((fun y => U₀ y.1 + W y.2) ∘ cut (B r j) t) (v+w) (a+b) := by
  refine ⟨?_, (h.spec.prod g).pull (chart_cut _ _) (fun x => by simp [glue])⟩
  intro z
  apply (cut (B r j) t).injective
  simp only [glue,Function.comp_apply,MeasurableEquiv.apply_symm_apply]
  rw [cut_apply,cut_apply]
  apply Prod.ext
  · exact h.consistent z
  · funext i
    change output r β z (B r j + i.val) =
      coord r β (N j) i (z (B r j + 0)) (z (B r j + i.val))
    rw [output_at hr (i.isLt.trans_le ht'),Nat.add_zero]

theorem end_segment (h : Rate r β) (j : ℕ) :
    Realizes (segment r β (N j) (Nat.mul_pos h.r_pos (N_pos j))) (c r β j) (e r β j) := by
  have g := segment_spec h (N_ge j) (Nat.mul_pos h.r_pos (N_pos j)) le_rfl
  rw [groups_end h.r_pos,h.partial_end le_rfl] at g
  exact g

theorem completed (h : Rate r β) (j : ℕ) :
    ∃ F U, Prefix r β (B r j) F U (β * B r j) (thirdSum r β j) := by
  induction j with
  | zero => exact ⟨_,_,start _ _⟩
  | succ j ih =>
    obtain ⟨F,U,g⟩ := ih
    obtain ⟨H,_,hH⟩ := end_segment h j
    have d := g.append h.r_pos _ le_rfl hH
    rw [B_succ,Nat.cast_add,Nat.cast_mul,mul_add,thirdSum,Finset.sum_range_succ]
    have eq : V (c r β j) + e r β j = β * (r * (N j : ℝ)) := by
      rw [c,e,h.exact_end (N_ge j)]
      ring
    rw [← eq]
    exact ⟨_,_,d⟩

end Planar.QP
