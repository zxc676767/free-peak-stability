import Z8GLayer

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

theorem positive_int (x : ℝ) :
    IntegrableOn (fun t => max (x-t) 0) I ∧
    (∫ t in I, max (x-t) 0) = (max x 0)^2/2 := by
  have he : (fun t => max (x-t) 0) = (Iio x).indicator (fun t => x-t) := by
    ext t
    by_cases ht : t < x
    · rw [indicator_of_mem (show t ∈ Iio x from ht),max_eq_left (sub_nonneg.mpr ht.le)]
    rw [indicator_of_not_mem (show t ∉ Iio x from ht),max_eq_right (sub_nonpos.mpr (not_lt.mp ht))]
  have hc : Continuous (fun t : ℝ => x-t) := by fun_prop
  rw [he,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio,
    setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
  refine ⟨hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_⟩
  rcases le_total x 0 with h|h
  · simp [show Ioo 0 x = ∅ by ext t; simp only [mem_Ioo,mem_empty_iff_false,iff_false]; exact fun ht => (not_lt.mpr h) (ht.1.trans ht.2),max_eq_right h]
  have hd (t : ℝ) : HasDerivAt (fun t => x*t - t^2/2) (x-t) t := by
    have h' := hasDerivAt_id' t
    convert (h'.const_mul x).sub ((h'.pow 2).div_const 2) using 1
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _),max_eq_left h]
  ring

theorem sq_integrable (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ) :
    Integrable (fun x => (max (U x) 0)^2) μ := by
  have hm := hi.sup (integrable_const (0:ℝ))
  apply hj.mono' ((hm.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards with x
  change ‖(max (U x) 0)^2‖ ≤ U x ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (U x) 0 with h|h
  · rw [max_eq_right h];simpa using sq_nonneg (U x)
  rw [max_eq_left h]

theorem excess_square (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ) :
    IntegrableOn (excess μ U) I ∧ (∫ t in I, excess μ U t) = square μ U / 2 := by
  let f := fun x (t : ℝ) => max (U x-t) 0
  have hf : Integrable (Function.uncurry f) (μ.prod (volume.restrict I)) := by
    have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict I)) :=
      (hi.aestronglyMeasurable.fst.sub measurable_snd.aestronglyMeasurable).sup
        aestronglyMeasurable_const
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall (fun x =>
      (positive_int (U x)).1),?_⟩
    apply ((sq_integrable hi hj).div_const 2).congr
    filter_upwards with x
    simp only [Function.uncurry,f,Real.norm_of_nonneg (le_max_right _ _)]
    exact (positive_int (U x)).2.symm
  refine ⟨hf.integral_prod_right,?_⟩
  change (∫ t in I, ∫ x, f x t ∂μ) = _
  rw [← integral_integral_swap (f:=f) hf,square,← integral_div]
  exact integral_congr_ae (Eventually.of_forall (fun x => (positive_int (U x)).2))

end Planar.Z8G