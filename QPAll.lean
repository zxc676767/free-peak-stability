import QPAppend
import QPRealize

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem all_segments (h : Rate r β) (j : ℕ) (ht : 0 < t) (ht' : t ≤ r*N j) :
    let n := B r j + t
    let P := marginal (process r β) n
    ∃ p, Density P p ∧ 0 < variance P p ∧
      |variance P p - β*n| ≤ (5+r)*Real.sqrt n := by
  obtain ⟨F,U,hf⟩ := completed h j
  obtain ⟨H,_,hg⟩ := segment_spec h (N_ge j) ht ht'
  obtain ⟨p,hp,hv,_⟩ := (hf.append h.r_pos ht ht' hg).realize
  refine ⟨p,hp,?_,?_⟩
  · rw [hv]
    have hv' (x : ℝ) : 0 < V x := by unfold V;nlinarith [sq_nonneg (x-2)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.pos.le (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg (hv' _) (Nat.cast_nonneg _))
  · rw [hv,Nat.cast_add,mul_add,add_sub_add_left_eq_sub]
    exact (h.incomplete (N_ge j) ht ht').trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity)))
        (by positivity))

theorem all_lengths (h : Rate r β) (n : ℕ) (hn : 0 < n) :
    let P := marginal (process r β) n
    ∃ p, Density P p ∧ 0 < variance P p ∧
      |variance P p - β*n| ≤ (5+r)*Real.sqrt n := by
  obtain ⟨j,⟨hj,hj'⟩,_⟩ := B_index h.r_pos hn
  rw [B_succ] at hj'
  have e := all_segments h j (show 0 < n - B r j by omega) (by omega)
  rw [Nat.add_sub_of_le hj.le] at e
  exact e

end Planar.QP
