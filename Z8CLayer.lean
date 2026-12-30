import Z7PNoise
import Z7LResult
import RefSquare
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1

theorem layer {w F : ℝ → ℝ} (hw : Continuous w)
    (hd : ∀ x, HasDerivAt F (w x) x) (hz : F 0 = 0)
    (hu : Measurable U) (hr : ∀ᵐ x ∂μ, U x ∈ Icc (0:ℝ) 1) :
    (∫ x, F (U x) ∂μ) =
      ∫ y in J, w y * (1 - μ.real {x | U x ≤ y}) := by
  let ν : Measure ℝ := volume.restrict J
  let g := fun x y => w y * BL.tail y (U x)
  have iw : Integrable w ν := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ig : Integrable (Function.uncurry g) (μ.prod ν) := by
    have hm : Measurable (Function.uncurry g) :=
      (hw.measurable.comp measurable_snd).mul (Measurable.ite
        (measurableSet_lt measurable_snd (hu.comp measurable_fst)) measurable_const measurable_const)
    apply ((integrable_const (μ:=μ) (1:ℝ)).mul_prod iw.abs).mono' hm.aestronglyMeasurable
    filter_upwards with p
    simp only [g, Function.uncurry, BL.tail]
    split <;> simp
  have hF : (∫ x, F (U x) ∂μ) = ∫ x, ∫ y, g x y ∂ν ∂μ := by
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    have h : g x = (Iio (U x)).indicator w := by
      ext y
      by_cases h : y < U x <;> simp [g,BL.tail,indicator,mem_Iio,h]
    have e : J ∩ Iio (U x) = Ioo 0 (U x) := by
      ext y
      exact ⟨fun hy => ⟨hy.1.1,hy.2⟩, fun hy => ⟨⟨hy.1,hy.2.le.trans hx.2⟩,hy.2⟩⟩
    dsimp only [ν]
    rw [h,setIntegral_indicator measurableSet_Iio,e,setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hx.1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
          (hw.intervalIntegrable _ _),hz,sub_zero]
  rw [hF,integral_integral_swap (f:=g) ig]
  apply integral_congr_ae
  filter_upwards with y
  simp only [g,integral_const_mul,Z7.tail_integral hu]

theorem scaled (hf : Law 0 f)
    (hr : ∀ᵐ x ∂sampling f, (n:ℝ)*information f x ∈ Icc (0:ℝ) 1) :
    (n:ℝ)*BL.mean f =
       (∫ y in J, (1-(sampling f).real {x | (n:ℝ)*information f x ≤ y})) ∧
    (n:ℝ)^2*BL.variance f =
      (∫ y in J, (2*y)*(1-(sampling f).real {x | (n:ℝ)*information f x ≤ y})) -
      ((n:ℝ)*BL.mean f)^2 := by
  letI := hf.sampling_prob
  let X := fun x => (n:ℝ)*information f x
  have hm : Measurable X := measurable_const.mul (CX.info_meas hf)
  have h₁ := layer (w:=fun _ => 1) (F:=fun x => x) continuous_const
    (fun x => hasDerivAt_id' x) rfl hm hr
  have h₂ := layer (w:=fun x => 2*x) (F:=fun x => x^2) (by fun_prop)
    (fun x => by simpa using (hasDerivAt_id' x).pow 2) (by norm_num) hm hr
  have hi : Integrable X (sampling f) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hr] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have hj : Integrable (fun x => X x^2) (sampling f) := by
    apply (integrable_const (1:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [hr] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hx.1 hx.2
  have he : (∫ x, X x ∂sampling f) = (n:ℝ)*BL.mean f := integral_const_mul _ _
  constructor
  · simpa only [one_mul,X,integral_const_mul,BL.mean] using h₁
  rw [← h₂,← he,← Ref.var_eq hi hj,he,BL.variance,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [X];ring)

end Planar.Z8C