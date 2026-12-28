import CXBRight

/-! Compensation for the independent exponential and the lifted stop-loss comparison. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

variable {D : ℝ → ℝ} {a b u c : ℝ}

theorem cost_cut (D : ℝ → ℝ) (u : ℝ) :
    (∫ t, D t * cut u t) = rightCost D 1 u := by
  rw [cut_repr,integral_indicator measurableSet_Ioi,rightCost]

theorem cost_call (D : ℝ → ℝ) (u : ℝ) :
    (∫ t, D t * max (t-u) 0) = rightCost D 0 u := by
  have e (t : ℝ) : D t * max (t-u) 0 = (Ioi u).indicator (fun z => D z * (z-u)) t := by
    by_cases h : u < t
    · rw [indicator_of_mem (show t ∈ Ioi u from h),max_eq_left (sub_nonneg.mpr h.le)]
    · rw [indicator_of_not_mem (show t ∉ Ioi u from h),max_eq_right (sub_nonpos.mpr
        (le_of_not_gt h)),mul_zero]
  simp_rw [rightCost,e,sub_zero]
  rw [integral_indicator measurableSet_Ioi]

theorem Balanced.cut_nonneg (hd : Balanced D) (h : Pattern D a b) (u : ℝ) :
    0 ≤ ∫ t, D t * cut u t := by
  rw [cost_cut]
  exact hd.cost_nonneg h ⟨zero_le_one,le_rfl⟩ u

theorem Balanced.call_nonneg (hd : Balanced D) (h : Pattern D a b) (u : ℝ) :
    0 ≤ ∫ t, D t * max (t-u) 0 := by
  rw [cost_call]
  exact hd.cost_nonneg h ⟨le_rfl,zero_le_one⟩ u

theorem Balanced.cut_pos (hd : Balanced D) (h : Pattern D a b)
    {u : ℝ} (hu : 0 < u) (hua : u ≤ a) (hp : ∀ t ∈ Ioo 0 u, 0 < D t) :
    0 < ∫ t, D t * cut u t := by
  rw [cost_cut]
  exact hd.left_pos h hu hua hp zero_le_one

theorem Balanced.call_pos (hd : Balanced D) (h : Pattern D a b)
    {u : ℝ} (hu : 0 < u) (hua : u ≤ a) (hp : ∀ t ∈ Ioo 0 u, 0 < D t) :
    0 < ∫ t, D t * max (t-u) 0 := by
  rw [cost_call]
  exact hd.left_pos h hu hua hp le_rfl

end Planar.CX

