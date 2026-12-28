import QPSegment

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {R T : Measure ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


def other (r t : ℕ) := t - groups r t

theorem step (hr : 0 < r) (t : ℕ) :
    groups r (t+1) = groups r t + (if t%r = 0 then 1 else 0) ∧
    other r (t+1) = other r t + (if t%r = 0 then 0 else 1) := by
  have hg : groups r t ≤ t := by
    by_cases h : t = 0
    · simp [h]
    exact groups_le_self hr (by omega)
  unfold other
  by_cases he : t%r = 0
  · have he' : groups r t = t/r := by
      have e := Nat.mod_add_div t r
      rw [he,zero_add] at e
      exact (congrArg (groups r) e.symm).trans (groups_end hr _)
    rw [groups_succ hr,if_pos he,if_pos he]
    omega
  rw [groups_succ hr,if_neg he,if_neg he]
  have := groups_nonzero hr he
  omega

theorem gm (hr : 0 < r) : Monotone (groups r) :=
  monotone_nat_of_le_succ fun i => by rw [(step hr i).1];omega
theorem om (hr : 0 < r) : Monotone (other r) :=
  monotone_nat_of_le_succ fun i => by rw [(step hr i).2];omega

abbrev Idx (r t : ℕ) := Fin (groups r t) ⊕ Fin (other r t)
def slot (hr : 0 < r) (i : Fin t) : Idx r t :=
  if hi : i.val%r = 0 then .inl ⟨groups r i,by
    have h := gm hr i.isLt
    rw [(step hr _).1,if_pos hi] at h
    exact h⟩
  else .inr ⟨other r i,by
    have h := om hr i.isLt
    rw [(step hr _).2,if_neg hi] at h
    exact h⟩

theorem strict_slot (hr : 0 < r) {i j : Fin t} (h : i < j) : slot hr i ≠ slot hr j := by
  have h₁ := gm hr (show i.val + 1 ≤ j.val from h)
  have h₂ := om hr (show i.val + 1 ≤ j.val from h)
  rw [(step hr _).1] at h₁
  rw [(step hr _).2] at h₂
  unfold slot
  split_ifs with hi hj hj <;> simp_all <;> omega

def positions (hr : 0 < r) (t : ℕ) : Idx r t ≃ Fin t :=
  (Equiv.ofBijective (slot hr) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j he => by
      rcases lt_trichotomy i j with h|h|h
      · exact (strict_slot hr h he).elim
      · exact h
      exact (strict_slot hr h he.symm).elim,
      by simp only [Idx,Fintype.card_sum,Fintype.card_fin,other]
         by_cases h : t=0
         · simp [h]
         exact (Nat.add_sub_of_le (groups_le_self hr (by omega))).symm⟩)).symm

end Planar.JP
