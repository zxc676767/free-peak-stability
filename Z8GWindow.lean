import Z8GLayer

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)


theorem mass_sub_excess (hi : Integrable U μ) (ht : 0 ≤ t) :
    mass μ U - excess μ U t = ∫ y in Ioc 0 t, tail μ U y := by
  let V := fun x => min (max (U x) 0) t
  have hj : Integrable V μ := (hi.sup (integrable_const _)).inf (integrable_const _)
  have hn : 0 ≤ᵐ[μ] V := Eventually.of_forall fun _ => le_min (le_max_right _ _) ht
  have h : mass μ U - excess μ U t = ∫ x, V x ∂μ := by
    unfold mass excess
    have hf : Integrable (fun x => max (U x) 0) μ := hi.sup (integrable_const _)
    have hg : Integrable (fun x => max (U x-t) 0) μ :=
      (hi.sub (integrable_const _)).sup (integrable_const _)
    rw [←integral_sub hf hg]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only [V]
    rcases le_total (U x) t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left (max_le h ht)]
    rw [max_eq_left (ht.trans h),min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [h,hj.integral_eq_integral_meas_lt hn]
  have e : (∫ y in I, tail μ V y) = ∫ y in I, (Iio t).indicator (tail μ U) y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : ¬ y < 0 := not_lt.mpr (le_of_lt hy)
    by_cases hyt : y < t
    · rw [indicator_of_mem (show y ∈ Iio t from hyt)]
      simp [tail,V,lt_min_iff,lt_max_iff,hyt,hy']
    rw [indicator_of_not_mem (show y ∉ Iio t from hyt)]
    simp [tail,V,lt_min_iff,hyt]
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_congr_set Ioo_ae_eq_Ioc] at e
  exact e

theorem excess_lower (hi : Integrable U μ) (hq : 0 < q) (hr : 0 < r)
    (he : ∀ z : ℝ, 0 ≤ z → tail μ U z ≤ q*Real.exp (-r*z/q)) (ht : 0 ≤ t) :
    mass μ U - q^2/r*(1-Real.exp (-r*t/q)) ≤ excess μ U t := by
  let F := fun z => -(q^2/r)*Real.exp (-r*z/q)
  have hc : Continuous (fun z => q*Real.exp (-r*z/q)) := by fun_prop
  have hd (z : ℝ) : HasDerivAt F (q*Real.exp (-r*z/q)) z := by
    convert ((((hasDerivAt_id' z).const_mul (-r)).div_const q).exp).const_mul (-(q^2/r)) using 1
    field_simp
    ring
  have h₁ : (∫ z in Ioc 0 t, q*Real.exp (-r*z/q)) = q^2/r*(1-Real.exp (-r*t/q)) := by
    rw [←intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        (hc.intervalIntegrable _ _)]
    simp only [F,mul_zero,zero_div,Real.exp_zero]
    ring
  have h₂ := setIntegral_mono_on ((mass_layer hi).1.mono_set (Ioc_subset_Ioi_self (b:=t)))
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun z hz => he z hz.1.le)
  rw [←mass_sub_excess hi ht,h₁] at h₂
  linarith only [h₂]

end Planar.Z8G
