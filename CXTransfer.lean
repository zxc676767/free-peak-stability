import CXKernel

/-! Transfer tests between the product probability and the real-line kernel. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {φ : ℝ → ℝ}

def noise : Measure ℝ :=
  (volume.restrict (Ici (0:ℝ))).withDensity (fun u => ENNReal.ofReal (Real.exp (-u)))
def Z (X : Ω → ℝ) (z : Ω × ℝ) : ℝ := X z.1 + z.2

theorem noise_int (f : ℝ → ℝ) : (∫ u, f u ∂noise) =
    ∫ u in Ici (0:ℝ), Real.exp (-u) * f u := by
  rw [noise,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem noise_iff (f : ℝ → ℝ) : Integrable f noise ↔
    IntegrableOn (fun u => Real.exp (-u) * f u) (Ici (0:ℝ)) := by
  rw [noise,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, IntegrableOn]

theorem k_shift (a : ℝ) (f : ℝ → ℝ) :
    (fun t => k a (a+t) * f (a+t)) =
      (Ici (0:ℝ)).indicator (fun t => Real.exp (-t)*f (a+t)) := by
  ext t
  simp [k,indicator,ite_mul]

theorem k_integral (a : ℝ) (f : ℝ → ℝ) :
    (∫ t, k a t * f t) = ∫ u, f (a+u) ∂noise := by
  rw [← integral_add_left_eq_self (fun t => k a t * f t) a, k_shift,
    integral_indicator measurableSet_Ici, noise_int]

theorem k_iff (a : ℝ) (hφ : Measurable φ) :
    Integrable (fun t => k a t * φ t) ↔ Integrable (fun u => φ (a+u)) noise := by
  rw [← (measurePreserving_add_left volume a).integrable_comp
    (show AEStronglyMeasurable (fun t => k a t * φ t) volume from
      ((k_meas measurable_const measurable_id).mul hφ).aestronglyMeasurable), noise_iff,
    ← integrable_indicator_iff measurableSet_Ici, ← k_shift]
  rfl

def ker (X : Ω → ℝ) (φ : ℝ → ℝ) (z : Ω × ℝ) := k (X z.1) z.2 * φ z.2

theorem ker_meas (hx : Measurable X) (hφ : Measurable φ) : Measurable (ker X φ) :=
  (k_meas (hx.comp measurable_fst) measurable_snd).mul (hφ.comp measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem ker_iff (hx : Measurable X) (hφ : Measurable φ) [SFinite noise] :
    Integrable (ker X φ) (μ.prod volume) ↔ Integrable (φ ∘ Z X) (μ.prod noise) := by
  have hm : Measurable (φ ∘ Z X) := hφ.comp ((hx.comp measurable_fst).add measurable_snd)
  rw [integrable_prod_iff (ker_meas hx hφ).aestronglyMeasurable,
    integrable_prod_iff hm.aestronglyMeasurable]
  simp only [ker, Function.comp_apply, Z, k_iff _ hφ, norm_mul,
    Real.norm_of_nonneg (k_mem _ _).1, k_integral _ (fun x => ‖φ x‖)]

theorem weighted_iff (hx : Measurable X) (hφ : Measurable φ) [SFinite noise] :
    Integrable (fun y => p μ X y * φ y) ↔ Integrable (φ ∘ Z X) (μ.prod noise) := by
  rw [← ker_iff hx hφ,integrable_prod_iff' (ker_meas hx hφ).aestronglyMeasurable,
    and_iff_right (show ∀ᵐ y : ℝ, Integrable (fun x => ker X φ (x,y)) μ from
      Eventually.of_forall fun y => (k_int (μ:=μ) hx y).mul_const (φ y))]
  simp only [ker,norm_mul,Real.norm_of_nonneg (k_mem _ _).1, integral_mul_const, ← p_eq hx]
  have hm := ((p_meas μ hx).mul hφ).aestronglyMeasurable (μ:=volume)
  simpa only [norm_mul,Real.norm_of_nonneg (p_nonneg _ _ _)] using
    (integrable_norm_iff hm).symm

theorem weighted (hx : Measurable X) (hφ : Measurable φ) [SFinite noise]
    (hi : Integrable (φ ∘ Z X) (μ.prod noise)) :
    (∫ y, p μ X y * φ y) = ∫ z, φ (Z X z) ∂μ.prod noise := by
  have he := (ker_iff hx hφ).mpr hi
  change _ = ∫ z, (φ ∘ Z X) z ∂μ.prod noise
  rw [integral_prod _ hi]
  trans ∫ z, ker X φ z ∂μ.prod volume
  · rw [integral_prod_symm _ he]
    simp only [ker,integral_mul_const,p_eq hx]
  · rw [integral_prod _ he]
    simp only [ker,k_integral,Function.comp_apply,Z]
end Planar.CX
