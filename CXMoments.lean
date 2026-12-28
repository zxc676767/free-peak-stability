import CXNoise
import CXBalance

/-! The first two moments of the lift and transfer of square integrability. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

omit [IsProbabilityMeasure μ] in
theorem fst_int (hi : Integrable X μ) :
    Integrable (fun z : Ω × ℝ => X z.1) (μ.prod noise) := by
  simpa only [mul_one] using hi.mul_prod (integrable_const (μ:=noise) (1:ℝ))

theorem snd_int (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hi : Integrable g noise) :
    Integrable (fun z : Ω × ℝ => g z.2) (μ.prod noise) := by
  simpa only [one_mul] using (integrable_const (μ:=μ) (1:ℝ)).mul_prod hi

theorem Z_int (hi : Integrable X μ) : Integrable (Z X) (μ.prod noise) :=
  (fst_int hi).add (snd_int _ noise_first)

theorem Z_mean (hi : Integrable X μ) :
    (∫ z, Z X z ∂μ.prod noise) = (∫ x, X x ∂μ)+1 := by
  unfold Z
  rw [integral_add (fst_int hi) (snd_int μ noise_first),integral_fun_fst,
      integral_fun_snd (fun u : ℝ => u),noise_mean]
  simp

theorem p_int (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) :
    Integrable (p μ X) := by
  simpa only [mul_one] using (weighted_iff (μ:=μ) hx
    (measurable_const (a:=(1:ℝ)))).mpr (integrable_const _)

theorem p_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) :
    (∫ t, p μ X t) = 1 := by
  simpa using weighted (μ:=μ) hx (measurable_const (a:=(1:ℝ))) (integrable_const _)

theorem p_mom (hx : Measurable X) (hi : Integrable X μ) :
    Integrable (fun t => p μ X t * t) :=
  (weighted_iff hx measurable_id).mpr (Z_int hi)

theorem p_mean (hx : Measurable X) (hi : Integrable X μ) :
    (∫ t, p μ X t * t) = (∫ x, X x ∂μ)+1 :=
  (weighted hx measurable_id (Z_int hi)).trans (Z_mean hi)

theorem p_second (hx : Measurable X) (hi : Integrable X μ)
    (h2 : Integrable (fun x => (X x)^2) μ) :
    Integrable (fun t => p μ X t * t^2) := by
  apply (weighted_iff hx (show Measurable (fun t : ℝ => t^2) by fun_prop)).mpr
  have he := ((fst_int h2).add ((hi.mul_prod noise_first).const_mul 2)).add
    (snd_int μ (noise_int_nat 2))
  apply he.congr
  filter_upwards with z
  simp only [Z,Pi.add_apply, Function.comp_apply]
  ring

theorem unlift_second (hx : Measurable X) (h2 : Integrable (fun t => p μ X t * t^2)) :
    Integrable (fun x => (X x)^2) μ := by
  have hi := (weighted_iff hx (show Measurable (fun t : ℝ => t^2) by fun_prop)).mp h2
  have hj : Integrable (fun z : Ω × ℝ => (X z.1)^2) (μ.prod noise) := by
    refine ((hi.const_mul 2).add ((snd_int μ (noise_int_nat 2)).const_mul 2)).mono'
      (show Measurable (fun z : Ω × ℝ => (X z.1)^2) by fun_prop).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Z,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X z.1)),Pi.add_apply,Function.comp_apply]
    nlinarith only [sq_nonneg (X z.1+2*z.2)]
  simpa using hj.integral_prod_left

theorem unlift_first (hx : Measurable X) (h2 : Integrable (fun x => (X x)^2) μ) :
    Integrable X μ := by
  refine (h2.add (integrable_const (1:ℝ))).mono' hx.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (X x+1)], by nlinarith [sq_nonneg (X x-1)]⟩

theorem balanced (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable X μ) (hj : Integrable Y ν) (he : (∫ x, X x ∂μ) = ∫ y,Y y ∂ν) :
    Balanced (fun t => p ν Y t - p μ X t) := by
  refine ⟨(p_int ν hy).sub (p_int μ hx),?_,?_,?_⟩
  · simp_rw [sub_mul]; exact (p_mom hy hj).sub (p_mom hx hi)
  · rw [integral_sub (p_int ν hy) (p_int μ hx), p_mass ν hy,p_mass μ hx,sub_self]
  · simp_rw [sub_mul]
    rw [integral_sub (p_mom hy hj) (p_mom hx hi),p_mean hx hi,p_mean hy hj,he,sub_self]

end Planar.CX
