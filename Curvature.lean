import Transform
import Differentiate

/-! Derivatives of the actual probability transform with the law fixed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
open Delta

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
variable (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1)
include hs hq

theorem first_transform : HasDerivAt (transform μ)
    (0 - (∫ t, F1 q t ∂μ) - ∫ z, G1 q (low z) ∂μ.prod μ) q := by
  have he : transform μ =ᶠ[𝓝 q]
      (fun v => 1 - (∫ t, F v t ∂μ) - ∫ z, G v (low z) ∂μ.prod μ) := by
    filter_upwards [lt_mem_nhds hq] with v hv
    exact transform_eq hs hv
  exact (((hasDerivAt_const q (1:ℝ)).sub
    (deriv_int_F (A := fun t : ℝ => t) measurable_id hs hq)).sub
    (deriv_int_G low_meas (low_mem hs) hq)).congr_of_eventuallyEq he

theorem second_transform : HasDerivAt (deriv (transform μ))
    (0 - (∫ t, F2 q t ∂μ) - ∫ z, G2 q (low z) ∂μ.prod μ) q := by
  have he : deriv (transform μ) =ᶠ[𝓝 q]
      (fun v => 0 - (∫ t, F1 v t ∂μ) - ∫ z, G1 v (low z) ∂μ.prod μ) := by
    filter_upwards [lt_mem_nhds hq] with v hv
    exact (first_transform hs hv).deriv
  exact (((hasDerivAt_const q (0:ℝ)).sub
    (deriv_int_F1 (A := fun t : ℝ => t) measurable_id hs hq)).sub
    (deriv_int_G1 low_meas (low_mem hs) hq)).congr_of_eventuallyEq he

include hu
theorem slope_bound :
    q*momW μ q/2 + (1-q)*((momR μ q)^2-minMoment μ q)/2 ≤
      deriv (transform μ) q - B q (momR μ q) := by
  have hf : momR μ q + q*momH μ q ≤ -(∫ t, F1 q t ∂μ) := by
    unfold momR momH
    rw [← integral_const_mul, ← integral_add (momR_integrable hs hq)
      ((momH_int hs hq).const_mul _), ← integral_neg]
    apply integral_mono_ae ((momR_integrable hs hq).add ((momH_int hs hq).const_mul q))
      (integrable_F1 (A := fun t : ℝ => t) measurable_id hs hq).neg
    filter_upwards [hs] with t ht
    change t^q + q * (t^q * (1-t)) ≤ - F1 q t
    linarith only [F1_bound hq hu ht]
  have hg : ((2*q-1)/2) * minMoment μ q ≤ -(∫ z, G1 q (low z) ∂μ.prod μ) := by
    unfold minMoment
    rw [← integral_const_mul, ← integral_neg]
    apply integral_mono_ae ((minPow_integrable hs (show 0 < q+1 by linarith)).const_mul _)
      (integrable_G1 low_meas (low_mem hs) hq).neg
    filter_upwards [low_mem hs] with z hz
    exact G1_bound hq hu hz
  rw [(first_transform hs hq).deriv]
  unfold B momW
  linarith only [hf, hg]

theorem curve_bound :
    deriv (deriv (transform μ)) q + (∫ t, F2 q t ∂μ) ≤ momR μ q ^ 2 := by
  rw [(second_transform hs hq).deriv, sub_add_eq_add_sub, sub_add_cancel, zero_sub, ← integral_neg]
  refine le_trans ?_ (minPow_bound hs hq)
  apply integral_mono_ae (integrable_G2 low_meas (low_mem hs) hq).neg
    (minPow_integrable hs (show 0 < 2*q by linarith))
  filter_upwards [low_mem hs] with z hz
  exact G2_bound hq hu hz

theorem curvature : deriv (deriv (transform μ)) q ≤ momR μ q ^ 2 := by
  have hf : 0 ≤ ∫ t, F2 q t ∂μ :=
    integral_nonneg_of_ae (hs.mono fun _ h => F2_bound hq hu h)
  linarith only [curve_bound hs hq hu, hf]

theorem curvature_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) :
    deriv (deriv (transform μ)) q < momR μ q ^ 2 := by
  have h : 0 ≤ᵐ[μ] fun t => F2 q t := hs.mono fun _ ht => F2_bound hq hu ht
  have hf : 0 < ∫ t, F2 q t ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae h) ?_
    intro he
    apply hne
    have hz := (integral_eq_zero_iff_of_nonneg_ae h
      (integrable_F2 (A := fun t : ℝ => t) measurable_id hs hq)).mp he.symm
    filter_upwards [hs, hz] with t ht heq
    exact (F2_vanish_iff hq hu ht).mp heq
  linarith only [curve_bound hs hq hu, hf]

theorem slope_ge_B : B q (momR μ q) ≤ deriv (transform μ) q := by
  have hw : 0 ≤ momW μ q := le_trans (by have := sharp_pos hq; positivity) (aux_sharp hs hq)
  have hmin := sub_nonneg.mpr (minMoment_bound hs hq hu)
  have h := sub_nonneg.mpr hu
  exact sub_nonneg.mp (le_trans (by positivity) (slope_bound hs hq hu))

theorem slope_nonneg : 0 ≤ deriv (transform μ) q :=
  (B_nonneg hq (momR_mem hs hq).1 (momR_mem hs hq).2).trans (slope_ge_B hs hq hu)

end Planar
