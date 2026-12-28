import JIImageLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

def shannon (f : Space n → ℝ) := -(∫ x, f x * Real.log (f x))
def varentropy (f : Space n → ℝ) := ∫ x, (-Real.log (f x) - shannon f)^2 ∂sampling f

theorem shannon_var (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    shannon f + Real.log (M f) = mean f ∧ varentropy f = variance f := by
  have he : shannon f + Real.log (M f) = mean f := (HR.at_one hf hn hs).2.2.2
  refine ⟨he,?_⟩
  rw [varentropy,variance,← he]
  apply integral_congr_ae
  rw [Filter.EventuallyEq,sampling,ae_withDensity_iff hf.usc.measurable.ennreal_ofReal]
  filter_upwards with x hx
  have hp : 0 < f x := by
    by_contra! h'
    exact hx (ENNReal.ofReal_eq_zero.mpr h')
  rw [information,Real.log_div hf.M_eq.1.ne' hp.ne']
  ring

variable (L : Space n ≃ₗ[ℝ] Space n) (z : Space n)

theorem image_peak (hf : Law s f) : M (imageDensity L z f) = scale L * M f := by
  obtain ⟨x,hx⟩ := hf.attained
  apply IsGreatest.csSup_eq
  refine ⟨⟨move L z x,?_⟩,?_⟩
  · simp only [imageDensity,back_move,hx]
  rintro _ ⟨y,rfl⟩
  exact mul_le_mul_of_nonneg_left (hf.M_eq.2 _) (scale_pos L).le

theorem image_info (hf : Law s f) (x : Space n) :
    information (imageDensity L z f) (move L z x) = information f x := by
  rw [information,information,image_peak L z hf,imageDensity,back_move,
    mul_div_mul_left _ _ (scale_pos L).ne']

theorem info_preserved (hf : Law s f) :
    (sampling (imageDensity L z f)).map (information (imageDensity L z f)) =
      (sampling f).map (information f) := by
  rw [← (transported L z hf).map_eq,
    Measure.map_map (CX.info_meas (image_law L z hf)) (move_cont L z).measurable]
  exact congrArg (Measure.map · (sampling f)) (funext (image_info L z hf))

theorem preserved (hf : Law s f) :
    mean (imageDensity L z f) = mean f ∧ variance (imageDensity L z f) = variance f := by
  have hm := CX.info_meas (image_law L z hf)
  have he : mean (imageDensity L z f) = mean f := by
    rw [mean,← (transported L z hf).map_eq,
      integral_map (move_cont L z).measurable.aemeasurable hm.aestronglyMeasurable]
    simp only [image_info L z hf,mean]
  refine ⟨he,?_⟩
  rw [variance,he,← (transported L z hf).map_eq,
    integral_map (move_cont L z).measurable.aemeasurable
      ((hm.sub measurable_const).pow_const (2:ℕ)).aestronglyMeasurable]
  simp only [image_info L z hf,variance]

/-- Coordinate invariance, including the law of information and the actual
translation in differential entropy under any nonsingular affine map. -/
theorem affine (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let g := imageDensity L z f
    Law s g ∧ MeasurePreserving (move L z) (sampling f) (sampling g) ∧
    M g = scale L * M f ∧
    (sampling g).map (information g) = (sampling f).map (information f) ∧
    shannon g = shannon f + Real.log |LinearMap.det L.toLinearMap| ∧
    mean g = mean f ∧ varentropy g = varentropy f ∧ variance g = variance f := by
  have hg := image_law L z hf
  obtain ⟨hm,hv⟩ := preserved L z hf
  obtain ⟨h₁,h₂⟩ := shannon_var hf hn hs
  obtain ⟨h₃,h₄⟩ := shannon_var hg hn hs
  refine ⟨hg,transported L z hf,image_peak L z hf,info_preserved L z hf,?_,hm,
    h₄.trans (hv.trans h₂.symm),hv⟩
  rw [hm,image_peak L z hf,Real.log_mul (scale_pos L).ne' hf.M_eq.1.ne',
    scale,abs_inv,Real.log_inv] at h₃
  linarith

end Planar.JI
