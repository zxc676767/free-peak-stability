import MKRolle

/-! One new derivative zero per gap, disjoint from the chosen nodes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

def Nodes (I : Set ℝ) (f : ℝ → ℝ) (A : Finset ℝ) :=
  ∀ x ∈ A, (x = 0 ∨ x ∈ I) ∧ f x = 0

def InnerNodes (I : Set ℝ) (f : ℝ → ℝ) (A : Finset ℝ) :=
  ∀ x ∈ A, x ∈ I ∧ f x = 0

theorem Regular.between (hf : Regular I f g) (hd : Dom I) (A : Finset ℝ)
    (hn : A.Nonempty) (ha : Nodes I f A) :
    ∃ B : Finset ℝ, B.card + 1 = A.card ∧ InnerNodes I g B ∧
      Disjoint A B ∧ ∀ x ∈ B, ∃ y ∈ A, x < y := by
  induction A using Finset.induction_on_max with
  | h0 => simp at hn
  | step a A hA ih =>
    have hnot : a ∉ A := fun h => (hA _ h).false
    rcases A.eq_empty_or_nonempty with rfl|hn'
    · exact ⟨∅,by simp,by simp [InnerNodes],by simp,by simp⟩
    have ha' : Nodes I f A := fun x hx => ha x (Finset.mem_insert_of_mem hx)
    obtain ⟨B,hc,hb,hdis,hlt⟩ := ih hn' ha'
    let y := A.max' hn'
    have hy : y ∈ A := A.max'_mem hn'
    have hy' : 0 ≤ y := (ha' y hy).1.elim (fun e => e.ge) fun h => (hd.pos _ h).le
    obtain ⟨ha₁,efa⟩ := ha a (Finset.mem_insert_self _ _)
    have hain : a ∈ I := ha₁.resolve_left (hy'.trans_lt (hA y hy)).ne'
    obtain ⟨z,hz,eg⟩ := hf.gap hd hy' hain (hA _ hy) ((ha' y hy).2.trans efa.symm)
    have hz₀ := hd.lower hain (hy'.trans_lt hz.1) hz.2.le
    have hAy : ∀ x ∈ A, x ≤ y := fun x hx => A.le_max' x hx
    have hBy (x) (hx : x ∈ B) : x < y := by
      obtain ⟨v,hv,h⟩ := hlt _ hx
      exact h.trans_le (hAy _ hv)
    have hz' : z ∉ B := fun h => not_le.mpr (hBy _ h) hz.1.le
    refine ⟨insert z B,?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_not_mem hz',Finset.card_insert_of_not_mem hnot,hc]
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨hz₀,eg⟩
      exact hb t ht
    · rw [Finset.disjoint_left]
      intro t ht ht'
      rcases Finset.mem_insert.mp ht' with rfl|ht'
      · rcases Finset.mem_insert.mp ht with e|ht
        · exact hz.2.ne e
        · exact not_le.mpr hz.1 (hAy _ ht)
      rcases Finset.mem_insert.mp ht with e|ht
      · exact ((hBy t ht').trans (hA _ hy)).ne e
      exact Finset.disjoint_left.mp hdis ht ht'
    · intro t ht
      refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hz.2
      exact (hBy _ ht).trans (hA _ hy)

theorem Regular.through_end (hf : Regular I f g) (hd : Dom I) (he : EndZero I f)
    (A : Finset ℝ) (ha : Nodes I f A) :
    ∃ B : Finset ℝ, B.card = A.card ∧ InnerNodes I g B ∧ Disjoint A B := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · exact ⟨∅,rfl,by simp [InnerNodes],by simp⟩
  obtain ⟨B,hc,hb,hdis,hlt⟩ := hf.between hd A hn ha
  let y := A.max' hn
  obtain ⟨hy,hy'⟩ := ha y (A.max'_mem hn)
  obtain ⟨z,hz,hz',hgz⟩ := hf.last hd he hy hy'
  have ht (t) (h : t ∈ A) : t < z := (A.le_max' t h).trans_lt hz'
  have hnot : z ∉ B := by
    intro h
    obtain ⟨v,hv,h⟩ := hlt z h
    exact not_le.mpr h (ht v hv).le
  refine ⟨insert z B, (Finset.card_insert_of_not_mem hnot).trans hc,?_,?_⟩
  · intro t h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨hz,hgz⟩
    exact hb t h
  · rw [Finset.disjoint_left]
    intro t h h'
    exact (Finset.mem_insert.mp h').elim (ht t h).ne (Finset.disjoint_left.mp hdis h)

end Planar.MT

