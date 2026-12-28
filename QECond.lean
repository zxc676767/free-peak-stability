import QEBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem conditional_error {S : Set (α × β)} (hs : MeasurableSet S)
    {F B : α → ℝ} (hf : Integrable F μ) (hb : Integrable B μ)
    (h : ∀ x, |ν.real (Prod.mk x ⁻¹' S) - F x| ≤ B x) :
    |(μ.prod ν).real S - ∫ x, F x ∂μ| ≤ ∫ x, B x ∂μ := by
  let R := fun x => ν.real (Prod.mk x ⁻¹' S)
  have hi : Integrable R μ := by
    have hm : Measurable R := (measurable_measure_prodMk_left hs).ennreal_toReal
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ R x from measureReal_nonneg)]
    exact measureReal_le_one
  have he : (μ.prod ν).real S = ∫ x, R x ∂μ := by
    have hI := ((integrable_const (1:ℝ) (μ:=μ.prod ν)).indicator hs)
    have hd := integral_indicator_const (μ:=μ.prod ν) (1:ℝ) hs
    rw [smul_eq_mul,mul_one] at hd
    rw [← hd,integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards with x
    have hx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hs
    have h' := integral_indicator_const (μ:=ν) (1:ℝ) hx
    rw [smul_eq_mul,mul_one] at h'
    exact h'
  rw [he,← integral_sub hi hf]
  exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hf).abs hb h)

end Planar.QE
