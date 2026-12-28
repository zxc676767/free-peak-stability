import DimensionHeight
import AnalyticHeightTail

/-! The original functional in all dimensions. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Dimension
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Density.exponent (h : Density s f) (hs : 0 < s) (α : ℝ) (x : Space n) :
    (f x)^(1-α) = (M f)^(1-α) * (g s f x)^((1-α)/s) := by
  have hp := (h.M_eq hs).1
  have he : s*((1-α)/s) = 1-α := mul_div_cancel₀ _ hs.ne'
  rw [g,Real.div_rpow (Real.rpow_nonneg (h.nonneg x) _) (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul (h.nonneg x), ← Real.rpow_mul hp.le,he]
  exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne').symm

theorem Density.power_integrable (h : Density s f) (hs : 0 < s) (ha : α < 1+s) :
    IntegrableOn (fun x => (f x)^(1-α)) (positive f) := by
  have hi := h.moment_integrable hs (Cubic.exponent_lower hs ha)
  have hm : Measurable (fun x : ℝ => x^((1-α)/s)) := measurable_id.pow_const _
  rw [law,integrable_map_measure hm.aestronglyMeasurable h.g_meas.aemeasurable,uniform,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (h.support_finite hs).ne)
      (ENNReal.inv_ne_top.mpr h.support_pos.ne')] at hi
  simp_rw [h.exponent hs α]
  exact hi.const_mul _

theorem Density.L_eq (h : Density s f) (hs : 0 < s) (α : ℝ) :
    L n s f α = (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
        ((M f)^(1-α) * (area (positive f) * (∫ x, x^((1-α)/s) ∂law s f))) := by
  have hm : Measurable (fun x : ℝ => x^((1-α)/s)) := measurable_id.pow_const _
  unfold L
  simp_rw [h.exponent hs α]
  rw [integral_const_mul,law,integral_map h.g_meas.aemeasurable hm.aestronglyMeasurable,
    uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change _ = _ * (_ * (area (positive f) * ((area (positive f))⁻¹ * _)))
  rw [← mul_assoc (area _),mul_inv_cancel₀ (h.area_pos hs).ne',one_mul]
  rfl

theorem Density.L_pos (h : Density s f) (hs : 0 < s) (ha : α < 1+s) :
    0 < L n s f α := by
  have ha' : 0 < 1-α+s := by linarith
  apply mul_pos
  · apply Finset.prod_pos
    intro i hi
    have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    linarith only [ha',mul_le_mul_of_nonneg_right hi' hs.le]
  have hm : MeasurableSet (positive f) := measurableSet_lt measurable_const h.usc.measurable
  have hx : ∀ᵐ x ∂volume.restrict (positive f), 0 < (f x)^(1-α) :=
    (ae_restrict_mem hm).mono (fun _ hx => Real.rpow_pos_of_pos hx _)
  apply (integral_pos_iff_support_of_nonneg_ae (hx.mono fun _ hx => hx.le)
    (h.power_integrable hs ha)).mpr
  exact h.support_pos.trans_le (by
    rw [Measure.restrict_apply' hm]
    exact measure_mono fun x hx => ⟨(Real.rpow_pos_of_pos hx (1-α)).ne',hx⟩)

theorem Density.L_analytic (h : Density s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (L n s f) (Iio (1+s)) := by
  haveI := h.prob hs
  have hc := Height.analytic_product_of_tail (C:=n) (h.support hs)
    (fun _ ht => (h.tail hs ht).2) hs (h.M_eq hs).1 (area (positive f)) n
  rw [funext (h.L_eq hs)]
  exact hc

theorem Density.logL_analytic (h : Density s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (fun t => Real.log (L n s f t)) (Iio (1+s)) :=
  fun _ ha => (Height.log_analytic (h.L_pos hs ha)).comp' (h.L_analytic hs _ ha)

end Planar.Dimension
