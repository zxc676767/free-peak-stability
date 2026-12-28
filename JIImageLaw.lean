import JIAffine

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

variable (L : Space n ≃ₗ[ℝ] Space n) (z : Space n)

theorem image_usc (hf : Law s f) : UpperSemicontinuous (imageDensity L z f) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  have he : imageDensity L z f ⁻¹' Ici a =
      back L z ⁻¹' (f ⁻¹' Ici (a / scale L)) := by
    ext x
    simp only [mem_preimage,mem_Ici,imageDensity,div_le_iff₀' (scale_pos L)]
  rw [he]
  exact (upperSemicontinuous_iff_isClosed_preimage.mp hf.usc _).preimage (back_cont L z)

theorem image_mass (hf : Law s f) :
    Integrable (imageDensity L z f) ∧ (∫ x, imageDensity L z f x) = 1 := by
  have he : ∫⁻ x, ENNReal.ofReal (imageDensity L z f x) = 1 := by
    letI := hf.sampling_prob
    have hm : IsProbabilityMeasure (sampling (imageDensity L z f)) := by
      rw [← (transported L z hf).map_eq]
      exact isProbabilityMeasure_map (move_cont L z).measurable.aemeasurable
    have hh := hm.measure_univ
    rwa [sampling,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have hp : 0 ≤ᵐ[volume] imageDensity L z f := Eventually.of_forall
    (fun _ => mul_nonneg (scale_pos L).le (hf.nonneg _))
  have hi : Integrable (imageDensity L z f) :=
    ⟨(image_usc L z hf).measurable.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hp,he];simp⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  refine ⟨hi,?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)] using congrArg ENNReal.toReal he

theorem image_law (hf : Law s f) : Law s (imageDensity L z f) := by
  have hp := scale_pos L
  have h (x : Space n) : x ∈ positive (imageDensity L z f) ↔ back L z x ∈ positive f :=
    mul_pos_iff_of_pos_left hp
  have hc : Convex ℝ (positive (imageDensity L z f)) := by
    intro x hx y hy i j hi hj hij
    rw [h,back_mix L z x y hij]
    exact hf.support_convex ((h _).mp hx) ((h _).mp hy) hi hj hij
  obtain ⟨hi,hm⟩ := image_mass L z hf
  refine ⟨fun _ => mul_nonneg hp.le (hf.nonneg _),hi,hm,image_usc L z hf,
    fun hs => ⟨hc,?_⟩,fun hs => ⟨hc,?_⟩,fun hs => ⟨hc,?_⟩⟩
  · intro x hx y hy i j hi hj hij
    have hh := (hf.shape.1 hs).2 ((h _).mp hx) ((h _).mp hy) hi hj hij
    simp only [imageDensity,back_mix L z x y hij,Real.mul_rpow hp.le (hf.nonneg _),smul_eq_mul]
    simp only [smul_eq_mul] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le s)]
  · intro x hx y hy i j hi hj hij
    have px : 0 < f (back L z x) := (h _).mp hx
    have py : 0 < f (back L z y) := (h _).mp hy
    have px' : 0 < f (i • back L z x+j • back L z y) := hf.support_convex px py hi hj hij
    have hh := (hf.shape.2.1 hs).2 px py hi hj hij
    simp only [imageDensity,back_mix L z x y hij,Real.log_mul hp.ne' px.ne',
      Real.log_mul hp.ne' py.ne',Real.log_mul hp.ne' px'.ne',smul_eq_mul]
    simp only [smul_eq_mul] at hh
    linarith only [hh,congrArg (fun t => t * Real.log (scale L)) hij]
  · intro x hx y hy i j hi hj hij
    have hh := (hf.shape.2.2 hs).2 ((h _).mp hx) ((h _).mp hy) hi hj hij
    simp only [imageDensity,back_mix L z x y hij,Real.mul_rpow hp.le (hf.nonneg _),smul_eq_mul]
    simp only [smul_eq_mul] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le s)]

end Planar.JI
