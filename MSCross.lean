import MSOrientation
import MSPartition

/-! Crossing one separator is a transposition of two evaluation
rows followed by a motion preserving all pairwise order relations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

variable {u : Fin m → ℝ}

theorem band.ne (h : band z x y) : z ≠ x := by unfold band at h; rcases h with h|h <;> linarith

theorem band.preserve (h : ∀ i, band (u i) x y) : Preserves (push u x) (push u y) := by
  apply Preserves.append (fun _ _ e => e)
  · intro i hi; rcases h i with hh|hh <;> linarith
  intro i hi; rcases h i with hh|hh <;> linarith

def move (u : Fin m → ℝ) (i : Fin m) (y : ℝ) := fun j => if j = i then y else u j

theorem push_move (u : Fin m → ℝ) (i : Fin m) (y : ℝ) :
    push (move u i y) (u i) = push u y ∘ Equiv.swap (Fin.last _) i.castSucc := by
  funext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j =>
    by_cases he : j = i
    · subst j; simp [move]
    have hn : j.castSucc ≠ i.castSucc := by simpa using he
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) hn,
      push_cast,move,if_neg he]

theorem band.cross {i : Fin m} (hl : x < u i) (hr : u i < y)
    (h : ∀ j, j ≠ i → band (u j) x y) :
    Preserves (push u x) (push (move u i y) (u i)) := by
  apply Preserves.append
  · intro a b he
    by_cases ha : a = i
    · subst a
      have hb : b ≠ i := fun e => he.ne (congrArg u e.symm)
      simp only [move,if_neg hb,↓reduceIte]
      rcases h b hb with hh|hh <;> linarith
    by_cases hb : b = i
    · subst b
      simp only [move,if_neg ha,↓reduceIte]
      rcases h a ha with hh|hh <;> linarith
    simpa only [move,if_neg ha,if_neg hb] using he
  · intro a ha
    have hn : a ≠ i := fun e => (ha.trans hl).ne (congrArg u e)
    simpa only [move,if_neg hn] using ha.trans hl
  intro a ha
  by_cases hn : a = i
  · simpa [move,hn] using hr
  simp only [move,if_neg hn]
  rcases h a hn with hh|hh <;> linarith

theorem V_alt (h : System I n w η k) (hm : m ≤ k)
    (hu : StrictMono u) (hi : ∀ i, u i ∈ I) :
    Alternates I u (fun t => 0 < V η (push u t)) := by
  constructor
  · intro x hx y hy hb
    exact V_preserve h (by omega) (push_inj hu.injective (fun i => (hb i).ne))
      (push_mem hi hx) (push_mem hi hy) (band.preserve hb)
  intro x hx y hy i hl hr hb
  have hnx (j) : u j ≠ x := by
    by_cases hj : j = i
    · exact hj.symm ▸ hl.ne'
    exact (hb j hj).ne
  have hny (j) : u j ≠ y := by
    by_cases hj : j = i
    · exact hj.symm ▸ hr.ne
    rcases hb j hj with hh|hh <;> linarith
  have hp : ∀ j, move u i y j ∈ I := by
    intro j; unfold move; split; exact hy; exact hi _
  have hv := V_preserve h (by omega) (push_inj hu.injective hnx) (push_mem hi hx)
    (push_mem hp (hi i)) (band.cross hl hr hb)
  have hz := V_ne h (by omega) (push_mem hi hy) (push_inj hu.injective hny)
  rw [push_move,V_swap _ (Fin.castSucc_ne_last _).symm,neg_pos] at hv
  exact hv.trans ⟨fun hh => not_lt.mpr hh.le,fun hh => lt_of_le_of_ne (not_lt.mp hh) hz⟩

theorem V_root (u : Fin m → ℝ) (i : Fin m) : V η (push u (u i)) = 0 := by
  have he : push u (u i) ∘ Equiv.swap (Fin.last _) i.castSucc = push u (u i) := by
    rw [← push_move]
    have hh : move u i (u i) = u := by
      ext j; simp [move]; exact fun e => congrArg u e.symm
    rw [hh]
  have hh := V_swap (η:=η) (push u (u i)) (Fin.castSucc_ne_last i).symm
  rw [he] at hh
  linarith only [hh]

end Planar.MT
