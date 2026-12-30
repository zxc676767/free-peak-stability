import Z8AExclude
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ} {α : ℝ}

def probBelow (μ : Measure Ω) (X : Ω → ℝ) (y : ℝ) := μ.real {x | X x ≤ y}

theorem sumCDF (h : Measurable X) (hp : 0 < α) (y : ℝ) :
    (∫ x, min 1 (Real.exp (α*X x - α*y)) ∂μ) =
      ∫ u, 1 - probBelow μ X (y-u/α) ∂noise := by
  let g := fun x u => BL.tail (α*y) (α*X x + u)
  have hi : Integrable (Function.uncurry g) (μ.prod noise) :=
    BL.tail_int ((measurable_const.mul (h.comp measurable_fst)).add measurable_snd) (α*y)
  calc
    _ = ∫ x, ∫ u, g x u ∂noise ∂μ := by simp only [g,BL.noise_tail]
    _ = ∫ u, ∫ x, g x u ∂μ ∂noise := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      have he : (fun x => g x u) = (fun x => BL.tail (y-u/α) (X x)) := by
        ext x
        have h₁ : α*y < α*X x + u ↔ y-u/α < X x := by
          conv_rhs => rw [← mul_lt_mul_iff_of_pos_left hp, mul_sub,mul_div_cancel₀ _ hp.ne', sub_lt_iff_lt_add]
        simp only [g,BL.tail,h₁]
      rw [he,Z7.tail_integral h]
      rfl

theorem tilt_as_cdf (h : Measurable X) (hp : 0 < α) (y : ℝ) :
    tiltCDF μ X α y = Real.exp (α*y) *
      ((∫ u, 1 - probBelow μ X (y-u/α) ∂noise) - (1 - probBelow μ X y)) := by
  have hx : Measurable (fun x => α*X x) := measurable_const.mul h
  have he : (fun x => k (α*X x) (α*y)) =
      fun x => min 1 (Real.exp (α*X x-α*y))-BL.tail y (X x) := by
    ext x
    simp only [k,mul_le_mul_iff_of_pos_left hp,BL.tail]
    rcases le_or_gt (X x) y with hh|hh
    · rw [if_pos hh,if_neg (not_lt.mpr hh),min_eq_right
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hh hp.le))),sub_zero]
    rw [if_neg (not_le.mpr hh),if_pos hh,min_eq_left
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh.le hp.le))),sub_self]
  have hl := p_eq (μ:=μ) hx (α*y)
  rw [p,he,integral_sub (Z7.survival_integrable hx _) (BL.tail_int h _),
    sumCDF h hp y,Z7.tail_integral h] at hl
  change Real.exp (-(α*y)) * tilt μ (fun x => α*X x) (α*y) = _ - (1-probBelow μ X y) at hl
  rw [tiltCDF, ← hl,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end Planar.Z8A