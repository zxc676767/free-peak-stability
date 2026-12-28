import KDCurvature

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
/-- A nonnegative bound in both orientations across a single subinterval. -/
structure Control (H D W : ℝ → ℝ) (t : ℝ) : Prop where
  weight : t ∈ I
  curve : ConcaveOn ℝ I W
  defect : ∀ x ∈ I, 0 ≤ D x
  compare : ∀ x ∈ I, ∀ y ∈ I,
    ((1-t)*t) * (H x - H y) ≤ gap W t x y + D x + D y

theorem Control.edge (h : Control H D W t)
    (hr : r ∈ I) (hp : p ∈ I) (hq : q ∈ I) (he : r+q=2*p) :
    |((1-t)*t)*(H p-H q)| ≤ (W p-W r)-(W q-W p) + D p+D q := by
  have ht := h.weight
  have hh : 1-t ∈ I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h₁ := h.compare p hp q hq
  have h₂ := h.compare q hq p hp
  rw [gap_rev] at h₂
  rw [abs_le]
  constructor
  · linarith only [h₂,curvature h.curve hh hr hp hq he]
  · linarith only [h₁,curvature h.curve ht hr hp hq he]

theorem telescope {f g w : ℕ → ℝ} (m : ℕ)
    (he : ∀ i ≤ m, |f (i+1)-f (i+2)| ≤ w i-w (i+1)+g (i+1)+g (i+2))
    (h0 : |f 1-f 0| ≤ w 0-w 1+g 1+g 0)
    (hm : ∀ i ≤ m, 0 ≤ w i-w (i+1)) :
    |f 0-f (m+2)| ≤ 2*(w 0-w (m+1)) + g 1+g 0 +
      ∑ i ∈ Finset.range (m+1), (g (i+1)+g (i+2)) := by
  have h₁ : |f 1-f (m+2)| ≤ w 0-w (m+1)+
      ∑ i ∈ Finset.range (m+1), (g (i+1)+g (i+2)) := by
    have hu := (Finset.abs_sum_le_sum_abs (fun i => f (i+1)-f (i+2))
      (Finset.range (m+1))).trans
      (Finset.sum_le_sum fun i hi => he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simp_rw [add_assoc (w _-w _) _ _] at hu
    rw [Finset.sum_add_distrib,Finset.sum_range_sub' (fun i => f (i+1)),
      Finset.sum_range_sub' w] at hu
    exact hu
  have hw : w (m+1) ≤ w 1 := by
    clear h₁
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact le_trans (sub_nonneg.mp (hm (m+1) le_rfl)) (ih
        (fun i hi => he i (Nat.le_succ_of_le hi))
        (fun i hi => hm i (Nat.le_succ_of_le hi)))
  rw [abs_sub_comm] at h0
  linarith only [abs_sub_le (f 0) (f 1) (f (m+2)),hw,h₁,h0]
end Planar.KD
