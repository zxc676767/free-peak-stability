import QBGroups

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k t : ℕ}


def kind (r : ℕ) (β : ℝ) (N i : ℕ) : Fin 3 :=
  if i%r = 0 then 0 else if i%r ≤ E r β N (i/r+1) - E r β N (i/r) then 1 else 2

@[simp] theorem kind_zero (r : ℕ) (β : ℝ) (N : ℕ) : kind r β N 0 = 0 := by
  simp [kind]

theorem groups_nonzero (hr : 0 < r) (hm : t%r ≠ 0) : groups r t = t/r+1 := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (t/r)]
    have hd := Nat.mod_add_div t r
    omega
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (t/r)]
  have hd := Nat.mod_add_div t r
  have hu := Nat.mod_lt t hr
  omega

theorem Rate.next (h : Rate r β) (ht : t < r*N) :
    groups r (t+1) = groups r t + (if kind r β N t = 0 then 1 else 0) ∧
    Epartial r β N (t+1) = Epartial r β N t + (if kind r β N t = 1 then 1 else 0) := by
  have hr : 0 < r := lt_trans (by decide) h.r_large
  rw [groups_succ hr,Epartial_succ hr]
  have hd := Nat.mod_add_div t r
  by_cases hm : t%r = 0
  · have hq : t/r < N := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    have he : t = r*(t/r) := by omega
    have hg : groups r t = t/r := by rw [he,groups_end hr, Nat.mul_div_cancel_left _ hr]
    have hp : Epartial r β N t = E r β N (t/r) := by
      conv => lhs;rw [he,h.partial_end hq.le]
    simp [hg,hp,kind,hm]
  have he : t-r*(t/r)-1 = t%r-1 := by omega
  simp only [kind,hm,if_false,Epartial,groups_nonzero hr hm,Nat.add_sub_cancel,he]
  split <;> simp <;> omega

theorem Rate.count_kinds (h : Rate r β) (ht : t ≤ r*N) :
    (∑ i : Fin t, if kind r β N i = 0 then 1 else 0) = groups r t ∧
    (∑ i : Fin t, if kind r β N i = 1 then 1 else 0) = Epartial r β N t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := h.next ht
    simp only [Fin.sum_univ_castSucc, Fin.coe_castSucc, Fin.val_last, ha,hb,hc,hd,and_self]

end Planar.QB
