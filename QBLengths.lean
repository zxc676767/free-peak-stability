import QBBase

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


def N (j : ℕ) : ℕ := 2^(2^(j+3))

def B (r j : ℕ) := r * (∑ i ∈ Finset.range j, N i)

theorem N_succ (j : ℕ) : N (j+1) = N j ^ 2 := by
  unfold N
  rw [show j+1+3=j+3+1 by omega,pow_succ 2 (j+3),pow_mul]

theorem N_ge (j : ℕ) : 144 ≤ N j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [N_succ]
    exact le_trans (by decide : 144 ≤ (144:ℕ)^2) (Nat.pow_le_pow_left ih 2)

theorem N_pos (j : ℕ) : 0 < N j := lt_of_lt_of_le (by decide) (N_ge j)

theorem N_strict : StrictMono N := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [N_succ,sq]
  exact lt_mul_of_one_lt_right (N_pos j) (lt_of_lt_of_le (by decide) (N_ge j))

theorem N_tendsto : Tendsto N atTop atTop := N_strict.tendsto_atTop

@[simp] theorem B_zero (r : ℕ) : B r 0 = 0 := by simp [B]

theorem B_succ (r j : ℕ) : B r (j+1) = B r j + r * N j := by
  rw [B,B, Finset.sum_range_succ, Nat.mul_add]

theorem B_strict (hr : 0 < r) : StrictMono (B r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [B_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (N_pos j))

theorem B_tendsto (hr : 0 < r) : Tendsto (B r) atTop atTop := (B_strict hr).tendsto_atTop

theorem B_index (hr : 0 < r) (ht : 0 < t) :
    ∃! j, B r j < t ∧ t ≤ B r (j+1) := by
  have he : ∃ j, t ≤ B r j := ((B_tendsto hr).eventually (eventually_ge_atTop t)).exists
  have hs : t ≤ B r (Nat.find he) := Nat.find_spec he
  have hpos : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,B_zero] at hs;omega
  let j := Nat.find he - 1
  have hj : j+1 = Nat.find he := Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
  have hlt : B r j < t := lt_of_not_ge (Nat.find_min he (by omega : j < Nat.find he))
  rw [← hj] at hs
  refine ⟨j,⟨hlt,hs⟩,?_⟩
  rintro i ⟨hl,hu⟩
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (not_lt_of_ge (hu.trans ((B_strict hr).monotone hij)) hlt)
  · exact hij
  exact False.elim (not_lt_of_ge (hs.trans ((B_strict hr).monotone hij)) hl)

theorem sum_N_le (j : ℕ) : (∑ i ∈ Finset.range j, N i) ≤ N j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,N_succ,sq]
    have hj := N_ge j
    calc
      _ ≤ N j + N j := Nat.add_le_add_right ih _
      _ = 2*N j := (two_mul _).symm
      _ ≤ N j * N j := Nat.mul_le_mul_right _ (by omega)

end Planar.QB
