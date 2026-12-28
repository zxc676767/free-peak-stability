import LeastDimension
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise RealInnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

/-- Direct use of the local Haar estimate at zero, after rescaling the map. -/
theorem image_null {L : ℝ≥0} (hx : LipschitzWith L X) (hz : volume S = 0) :
    volume (X '' S) = 0 := by
  let A := (0 : Space n →L[ℝ] Space n)
  let m : ℝ≥0 := ‖A.det‖₊+1
  have hm : ENNReal.ofReal |A.det| < m := by
    rw [← Real.norm_eq_abs,← coe_nnnorm,ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe]
    exact lt_add_one _
  obtain ⟨δ,hδ,hp⟩ := ((addHaar_image_le_mul_of_det_lt volume A hm).and
    self_mem_nhdsWithin).exists
  have hδ' : 0 < (δ:ℝ) := NNReal.coe_pos.mpr hp
  let a := (δ:ℝ)/(L+1)
  have ha : 0 < a := by unfold a; positivity
  have hl : a*L ≤ (δ:ℝ) := by
    calc
      _ ≤ a*(L+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hs : ApproximatesLinearOn ((fun w => a • w) ∘ X) A S δ := by
    intro x _ y _
    simp only [A,Function.comp_apply,ContinuousLinearMap.zero_apply,sub_zero,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hx.norm_sub_le x y) ha.le).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have h := hδ S _ hs
  rw [hz,mul_zero,Set.image_comp,Set.image_smul,Measure.addHaar_smul_of_nonneg volume ha.le,
    nonpos_iff_eq_zero,mul_eq_zero] at h
  exact h.resolve_left (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'

end Planar.LR
