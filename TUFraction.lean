import TFModels
import TUBase

/-! Mean deficit as a ratio of raw moments and a lower bound from the discarded tail. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

theorem Model.reference_formula (h : Model I n w l) :
    referenceMean I n w l * J I n w = ∫ t in I, l t*t^n*w t := by
  rw [referenceMean,← integral_mul_const]
  apply setIntegral_congr_fun h.dom.isOpen.measurableSet
  intro t _
  simp only [T]
  have hp := h.J_pos
  field_simp

theorem Model.d_formula (h : Model I n w l) (a : ℝ) :
    d I n w l (U I n w a) = referenceMean I n w l -
      (∫ t in I,l t*clip n a t*w t) / mass I w (clip n a) := by
  calc
    _ = (∫ t in I, l t*T I n w t*w t) - (∫ t in I, l t*U I n w a t*w t) := by
      rw [← integral_sub h.lT_int (h.lU_int a)]
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = _ := by
      rw [referenceMean,← integral_div]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [U]
      ring

theorem Model.d_lower (h : Model I n w l) (ha : a ∈ I) :
    (l a - referenceMean I n w l) * (J I n w - mass I w (clip n a)) ≤
      d I n w l (U I n w a) * mass I w (clip n a) := by
  have hp := h.mass_pos (mem_insert_of_mem (0:ℝ) ha)
  have h₁ := (h.pow_int.integrable.sub (h.clip_int a)).const_mul (l a)
  have h₂ := h.lpow_int.integrable.sub (h.lclip_int a)
  have he : (∫ t in I,l a*(t^n*w t-clip n a t*w t)) ≤
      (∫ t in I,l t*t^n*w t-l t*clip n a t*w t) := by
    refine integral_mono_ae h₁ h₂ ?_
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    rw [clip,if_neg (h.dom.pos _ ha).ne']
    rcases le_or_gt t a with ht'|ht'
    · rw [min_eq_left (pow_le_pow_left₀ (h.dom.pos _ ht).le ht' n)]
      simp
    have hw := h.wp _ ht
    linarith only [mul_le_mul_of_nonneg_right (h.ls ha ht ht').le
      (mul_nonneg (sub_nonneg.mpr (min_le_left (t^n) (a^n))) hw.le)]
  rw [integral_const_mul,integral_sub h.pow_int (h.clip_int a),
    integral_sub h.lpow_int (h.lclip_int a),← h.reference_formula] at he
  change l a * (J I n w - mass I w (clip n a)) ≤ _ at he
  rw [h.d_formula,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [he]

end Planar.TF

