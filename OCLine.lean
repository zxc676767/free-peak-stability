import OCRigidity
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

theorem collinear (h : LH.Body P) (hv : volume.real P=0) : Collinear ℝ P := by
  have he : ¬(interior P).Nonempty := by
    intro hi
    have hp : volume P ≠ 0 := ne_of_gt
      ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset))
    exact (ENNReal.toReal_pos hp h.compact.measure_lt_top.ne).ne' hv
  rw [h.convex.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ h.nonempty] at he
  have hf := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
  rw [finrank_top,show Module.finrank ℝ (Space 2)=2 by
    simp [Space,finrank_euclideanSpace]] at hf
  exact collinear_iff_finrank_le_one.mpr (Nat.le_of_lt_succ hf)

theorem proper (hv : volume.real P=0) (hm : 0<mixed K P)
    (x : Space 2) : P ≠ {x} := by
  intro he
  have ha : K+P=LP.move (-x) K := by
    rw [he,LP.move]
    ext a
    simp [Set.mem_add,sub_eq_add_neg]
  have ht : mixed K P=0 := by rw [mixed,ha,LP.move_vol,hv]; ring
  exact hm.ne' ht

end Planar.OC
