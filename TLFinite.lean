import CXMoments

/-! For finite restrictions of the reference measure, convolution with
the independent exponential preserves mass and increases the first
moment by that mass. Retaining the original mass avoids conditioning
on a set before positivity has been established. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.TL
open CX
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → ℝ} {φ : ℝ → ℝ}

theorem finite_weighted (hx : Measurable X) (hφ : Measurable φ)
    (hi : Integrable (φ ∘ Z X) (μ.prod noise)) :
    (∫ y, p μ X y * φ y) = ∫ z, φ (Z X z) ∂μ.prod noise := by
  have he := (ker_iff hx hφ).mpr hi
  change _ = ∫ z, (φ ∘ Z X) z ∂μ.prod noise
  rw [integral_prod _ hi]
  trans ∫ z, ker X φ z ∂μ.prod volume
  · rw [integral_prod_symm _ he]
    simp only [CX.ker,integral_mul_const,p_eq hx]
  · rw [integral_prod _ he]
    simp only [CX.ker,k_integral,Function.comp_apply,Z]

theorem finite_mass (hx : Measurable X) :
    (∫ y, p μ X y) = μ.real univ := by
  have hh := finite_weighted (μ:=μ) hx (measurable_const (a:=(1:ℝ))) (integrable_const _)
  have he : (μ.prod noise) univ = μ univ := by
    rw [← univ_prod_univ,Measure.prod_prod,show noise univ = 1 from measure_univ,mul_one]
  simpa [Measure.real,he] using hh

theorem finite_mean (hx : Measurable X) (hi : Integrable X μ) :
    (∫ y, p μ X y * y) = (∫ x, X x ∂μ) + μ.real univ := by
  have h₁ : Integrable (fun z : Ω × ℝ => X z.1) (μ.prod noise) := by
    simpa only [mul_one] using hi.mul_prod (integrable_const (μ:=noise) (1:ℝ))
  have h₂ : Integrable (fun z : Ω × ℝ => z.2) (μ.prod noise) := by
    simpa only [one_mul] using (integrable_const (μ:=μ) (1:ℝ)).mul_prod noise_first
  have hz : Integrable (id ∘ Z X) (μ.prod noise) := h₁.add h₂
  have he := finite_weighted hx measurable_id hz
  simp only [id_eq,Z] at he
  rw [he]
  rw [integral_add h₁ h₂,integral_fun_fst,integral_fun_snd (fun t : ℝ => t),noise_mean]
  simp

end Planar.TL
