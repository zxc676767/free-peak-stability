import MERolle

/-! Distinct exponential frequencies. Removing a nonzero term by
division and differentiation reduces the bound by one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

variable {ι : Type*} {A : Finset ι} {b c : ι → ℝ}

def expSum (A : Finset ι) (b c : ι → ℝ) (x : ℝ) := ∑ i ∈ A, c i * Real.exp (b i*x)

theorem expSum_deriv (A : Finset ι) (b c : ι → ℝ) (x : ℝ) :
    HasDerivAt (expSum A b c) (expSum A b (fun i => c i*b i) x) x := by
  unfold expSum
  apply HasDerivAt.sum
  intro i _
  convert (((hasDerivAt_id' x).const_mul (b i)).exp).const_mul (c i) using 1
  ring

theorem expSum_zeros (ha : A.Nonempty) (hb : Set.InjOn b ↑A) (hc : ∀ i ∈ A, c i ≠ 0) :
    Zeros univ (expSum A b c) (A.card-1) := by
  induction A using Finset.induction_on generalizing b c with
  | empty => exact (Finset.not_nonempty_empty ha).elim
  | @insert i A hi ih =>
    have hci := hc i (Finset.mem_insert_self _ _)
    by_cases he : A.Nonempty
    · let b' := fun j => b j - b i
      let c' := fun j => c j*b' j
      have hb' : Set.InjOn b' ↑A := by
        intro u hu v hv huv
        exact hb (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv)
          (sub_left_inj.mp huv)
      have hc' (j) (hj : j ∈ A) : c' j ≠ 0 := by
        apply mul_ne_zero (hc _ (Finset.mem_insert_of_mem hj))
        apply sub_ne_zero.mpr
        intro h
        have hji : j = i := hb (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) h
        exact hi (hji ▸ hj)
      have hd := ih he hb' hc'
      have hf (x : ℝ) : HasDerivAt (fun t => c i + expSum A b' c t) (expSum A b' c' x) x :=
        (expSum_deriv A b' c x).const_add _
      have heq (x : ℝ) : c i + expSum A b' c x =
          Real.exp (-(b i*x)) * expSum (insert i A) b c x := by
        rw [expSum,expSum,Finset.sum_insert hi,mul_add,Finset.mul_sum]
        congr 1
        · rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm (Real.exp _) (c j),← Real.exp_add]
        dsimp only [b']
        ring_nf
      have hcard : A.card-1+1 = (insert i A).card-1 := by
        rw [Finset.card_insert_of_not_mem hi]
        have hh := Finset.card_pos.mpr he
        omega
      rw [← hcard]
      apply (rolle_bound hf hd).substitute (D:=id) (fun _ _ _ _ e => e)
      intro x _ hx
      simp only [id_eq,heq,hx,mul_zero]
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    intro B hB
    have hl : B = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro x hx
      have hx' := (hB x hx).2
      simp [expSum,hci,(Real.exp_pos _).ne'] at hx')
    simp [hl]

theorem expSum_bound (A : Finset ι) (hb : Set.InjOn b ↑A) (hc : ∃ i ∈ A, c i ≠ 0) :
    Zeros univ (expSum A b c) (A.card-1) := by
  let B := A.filter fun i => c i ≠ 0
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have hh : expSum A b c = expSum B b c := by
    funext x
    exact (Finset.sum_subset hsub (fun i hi hn => by
      have he : c i = 0 := by
        by_contra he'
        exact hn (Finset.mem_filter.mpr ⟨hi,he'⟩)
      rw [he,zero_mul])).symm
  obtain ⟨i,hi,hc⟩ := hc
  rw [hh]
  exact (expSum_zeros (show B.Nonempty from ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩⟩)
    (hb.mono hsub) (fun _ h => (Finset.mem_filter.mp h).2)).raise
    (Nat.sub_le_sub_right (Finset.card_le_card hsub) _)

end Planar.MT
