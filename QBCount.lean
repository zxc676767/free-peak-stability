import QBBase

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k : ℕ}


theorem Rate.target_pos (h : Rate r β) (hk : k ≤ N) : 0 ≤ target r β N k := by
  by_cases hn : N = 0
  · have e : k = 0 := by omega
    simp [e,target]
  rw [target,sub_nonneg,div_le_iff₀ (by positivity : 0 < (72:ℝ)*N)]
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  have hk'' : (k:ℝ) ≤ (r:ℝ)*β*k :=
    le_mul_of_one_le_left (by positivity) h.lower.le
  rw [sq]
  exact (mul_le_mul hk'' (show (k:ℝ) ≤ 72*N by linarith)
    (by positivity) ((Nat.cast_nonneg _).trans hk''))

theorem Rate.floor_le (h : Rate r β) (hk : k ≤ N) :
    (E r β N k : ℝ) ≤ target r β N k := Nat.floor_le (h.target_pos hk)

theorem floor_gt (r : ℕ) (β : ℝ) (N k : ℕ) :
    target r β N k < (E r β N k:ℝ)+1 := Nat.lt_floor_add_one _

theorem Rate.step (h : Rate r β) (hk : k < N) :
    target r β N k ≤ target r β N (k+1) ∧
    target r β N (k+1) ≤ target r β N k + (r-1:ℕ) := by
  have hn : 0 < N := by omega
  have hr := h.r_large
  have hk' : (k:ℝ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hk)
  have hl : (2*(k:ℝ)+1)/(72*N) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)];linarith
  have he : target r β N (k+1) =
      target r β N k + ((r:ℝ)*β - (2*(k:ℝ)+1)/(72*N)) := by
    unfold target
    rw [Nat.cast_add,Nat.cast_one]
    ring
  rw [he,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have hc : 0 ≤ (2*(k:ℝ)+1)/(72*N) := by positivity
  constructor <;> linarith [h.lower,h.upper]

theorem Rate.count (h : Rate r β) (hk : k < N) :
    E r β N k ≤ E r β N (k+1) ∧ E r β N (k+1) ≤ E r β N k + (r-1) := by
  obtain ⟨hm,hu⟩ := h.step hk
  refine ⟨Nat.floor_mono hm,?_⟩
  exact (Nat.floor_mono hu).trans_eq (Nat.floor_add_natCast (h.target_pos hk.le) _)

end Planar.QB
