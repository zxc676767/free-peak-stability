import Height
import Transform

/-! An upper bound on the first derivative from monotonicity of the raw
height moment. This argument does not differentiate negative moments
under the integral sign. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ}

theorem height_antitone (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2) :
    AntitoneOn (fun v : ℝ => ∫ x, x^(v-1) ∂ν) (Ioi (0:ℝ)) := by
  intro u hu v hv' huv
  refine integral_mono_ae (height_integrable hv he hv') (height_integrable hv he hu) ?_
  filter_upwards [hv] with x hx
  exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (sub_le_sub_right huv 1)

/-- Cross-multiplication gives a right-sided comparison with a quadratic.
Its derivative at the contact point bounds the derivative of the transform. -/
theorem transform_upper (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2)
    (hq : 0 < q) :
    q*(q+1)*deriv (transform μ) q ≤ (2*q+1)*transform μ q := by
  have hrep (v : ℝ) (h : 0 < v) :
      transform μ v = v*(v+1)/2 * (∫ x, x^(v-1) ∂ν) :=
    (height_moment hs hv he h).symm
  by_cases hd : DifferentiableAt ℝ (transform μ) q
  · let D := fun v : ℝ => q*(q+1)*transform μ v - v*(v+1)*transform μ q
    have hD : HasDerivAt D (q*(q+1)*deriv (transform μ) q - (2*q+1)*transform μ q) q := by
      have hi := hasDerivAt_id' q
      unfold D
      convert (hd.hasDerivAt.const_mul (q*(q+1))).sub
        ((hi.mul (hi.add_const 1)).mul_const (transform μ q)) using 1
      ring
    have hzero : D q = 0 := sub_self _
    have hneg (v : ℝ) (h : q < v) : D v ≤ 0 := by
      have h' := hq.trans h
      have hm := height_antitone hv he (mem_Ioi.mpr hq) (mem_Ioi.mpr h') h.le
      unfold D
      rw [hrep q hq, hrep v h']
      have hc : 0 ≤ q*(q+1)*v*(v+1)/2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left hm hc]
    apply sub_nonpos.mp
    apply le_of_tendsto <| (hasDerivWithinAt_iff_tendsto_slope' not_mem_Ioi_self).mp
      hD.hasDerivWithinAt
    filter_upwards [self_mem_nhdsWithin] with v hv'
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hneg v hv') (sub_nonneg.mpr (le_of_lt hv'))
  · rw [deriv_zero_of_not_differentiableAt hd, mul_zero, hrep q hq]
    have hnonneg : 0 ≤ ∫ x, x^(q-1) ∂ν := by
      exact integral_nonneg_of_ae (hv.mono fun x hx => Real.rpow_nonneg hx.1.le _)
    positivity

end Planar
