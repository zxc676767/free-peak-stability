import QBCount

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k t : ℕ}


def groups (r t : ℕ) := (t+r-1)/r

def Epartial (r : ℕ) (β : ℝ) (N t : ℕ) : ℕ :=
  let a := groups r t - 1
  E r β N a + min (E r β N (a+1)-E r β N a) (t-r*a-1)

@[simp] theorem groups_zero (r : ℕ) : groups r 0 = 0 := by
  by_cases h : r = 0
  · simp [groups,h]
  exact Nat.div_eq_of_lt (by omega)

@[simp] theorem Epartial_zero (r : ℕ) (β : ℝ) (N : ℕ) : Epartial r β N 0 = 0 := by
  simp [Epartial]

theorem groups_succ (hr : 0 < r) (t : ℕ) : groups r (t+1) = t/r+1 := by
  unfold groups
  rw [show t+1+r-1=t+r by omega, Nat.add_div_right t hr]

theorem groups_pos (hr : 0 < r) (ht : 0 < t) : 0 < groups r t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [groups_succ hr];exact Nat.succ_pos _

theorem groups_bounds (hr : 0 < r) (ht : 0 < t) :
    r*(groups r t-1) < t ∧ t ≤ r*groups r t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [groups_succ hr,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one]
  have hm := Nat.mod_lt j hr
  have hd := Nat.mod_add_div j r
  omega

theorem groups_le_self (hr : 0 < r) (ht : 0 < t) : groups r t ≤ t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [groups_succ hr]
  exact Nat.succ_le_succ (Nat.div_le_self _ _)

theorem groups_le (hr : 0 < r) (ht' : t ≤ r*N) : groups r t ≤ N := by
  cases t with
  | zero => simp
  | succ t =>
    rw [groups_succ hr,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hr,Nat.mul_comm N]
    exact ht'

theorem groups_end (hr : 0 < r) (N : ℕ) : groups r (r*N) = N := by
  have hg := groups_le hr (le_refl (r*N))
  by_cases hn : N = 0
  · omega
  exact le_antisymm hg (Nat.le_of_mul_le_mul_left (groups_bounds hr
    (mul_pos hr (Nat.pos_of_ne_zero hn))).2 hr)

theorem Epartial_succ (hr : 0 < r) (β : ℝ) (N t : ℕ) :
    Epartial r β N (t+1) =
    E r β N (t/r) + min (E r β N (t/r+1)-E r β N (t/r)) (t%r) := by
  simp only [Epartial,groups_succ hr,Nat.add_sub_cancel]
  rw [show t+1-r*(t/r)-1=t%r by have := Nat.mod_add_div t r;omega]

theorem Rate.partial_end (h : Rate r β) (hk : k ≤ N) :
    Epartial r β N (r*k) = E r β N k := by
  have hr : 0 < r := lt_trans (by decide) h.r_large
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨ha,hb⟩ := h.count hk
    simp only [Epartial,groups_end hr,Nat.add_sub_cancel]
    rw [Nat.mul_add,Nat.mul_one]
    omega

end Planar.QB
