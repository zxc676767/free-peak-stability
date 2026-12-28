import HPArc

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
def vertex (θ m : ι → ℝ) (i : ι) : Plane :=
  ∑ k, if k < i then edge θ m k else 0

def ClosedChain (θ m : ι → ℝ) := ∑ k, edge θ m k = 0

theorem Angles.diff (ht : Angles θ) (hc : ClosedChain θ m) (i j : ι) :
    vertex θ m j - vertex θ m i =
      ∑ k, if turn θ i k < turn θ i j then edge θ m k else 0 := by
  have eq (k : ι) :
      (if turn θ i k < turn θ i j then edge θ m k else 0) =
      (if k < j then edge θ m k else 0) - (if k < i then edge θ m k else 0) +
      (if j < i then edge θ m k else 0) := by
    simp only [ht.arc]
    rcases lt_or_ge j i with h|h
    · rcases lt_or_ge k j with u|u
      · simp [h,u,u.trans h]
      · by_cases v : k < i
        · simp [h,not_lt.mpr u,v,not_le.mpr v]
        · simp [h,not_lt.mpr u,v,le_of_not_gt v]
    · rcases lt_or_ge k i with v|v
      · simp [not_lt.mpr h,v,not_le.mpr v,lt_of_lt_of_le v h]
      · simp [not_lt.mpr h,not_lt.mpr v,v]
  unfold ClosedChain at hc
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  by_cases hh : j < i <;> simp [vertex,hh,hc]

theorem Angles.expose (ht : Angles θ) (hm : ∀ i, 0 ≤ m i) (hc : ClosedChain θ m)
    (i j : ι) : normal (θ i) (vertex θ m j) ≤ normal (θ i) (vertex θ m i) := by
  rw [← sub_nonpos,← map_sub,ht.diff hc,map_sum]
  rcases le_total (turn θ i j) π with h|h
  · apply Finset.sum_nonpos
    intro k _
    split
    · rename_i hu
      exact ht.after hm i k (hu.le.trans h)
    · simp
  · have h0 : (∑ k, normal (θ i) (edge θ m k)) = 0 := by
      rw [← map_sum,show ∑ k, edge θ m k = 0 from hc, map_zero]
    refine le_trans (Finset.sum_le_sum ?_) h0.le
    intro k _
    split
    · exact le_rfl
    · rename_i hu
      rw [map_zero]
      exact ht.before hm i k (h.trans (le_of_not_gt hu))
end Planar.HP.Chain
