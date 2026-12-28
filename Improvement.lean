import Profiles
import Remainders

/-! An additional estimate beyond the displayed (8.8).
It keeps the quantitative curvature contribution, without an unknown derivative.
The divided form explicitly assumes a positive prescribed moment. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
variable (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1)
include hs hq hu

theorem transform_lower : q*(1+q)/2 ≤ transform μ q := by
  have hr := momR_mem hs hq
  have ht : minMoment μ q ≤ 1 :=
    (minMoment_bound hs hq hu).trans (by nlinarith [hr.1,hr.2])
  have h := sub_nonneg.mpr hu
  unfold transform
  linarith only [mul_le_mul_of_nonneg_left (H_upper hs hq hu) h,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hq.le h)]

/-- Integrate the tangent inequality for the square at any real c. -/
theorem curvature_tangent (c : ℝ) :
    2*q*(2*c*momH μ q-c^2*momR μ q) ≤ ∫ t, F2 q t ∂μ := by
  unfold momH momR
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((momH_int hs hq).const_mul _) ((momR_integrable hs hq).const_mul _),
    ← integral_const_mul]
  apply integral_mono_ae ((((momH_int hs hq).const_mul (2*c)).sub
    ((momR_integrable hs hq).const_mul (c^2))).const_mul (2*q))
    (integrable_F2 (A := fun t : ℝ => t) measurable_id hs hq)
  filter_upwards [hs] with t ht
  change 2*q*(2*c*(t^q*(1-t))-c^2*t^q) ≤ F2 q t
  apply le_trans _ (F2_quantitative hq hu ht)
  have htq := Real.rpow_nonneg ht.1 q
  linarith only [show 0 ≤ 2*q*t^q*(1-t-c)^2 by positivity]

theorem curvature_gain (hr : 0 < momR μ q) :
    2*q * momH μ q ^ 2 / momR μ q ≤ momR μ q ^ 2 - deriv (deriv (transform μ)) q := by
  have e : 2*q * momH μ q ^ 2 / momR μ q =
      2*q*(2*(momH μ q/momR μ q)*momH μ q-(momH μ q/momR μ q)^2*momR μ q) := by
    field_simp
    ring
  rw [e]
  linarith only [curvature_tangent hs hq hu (momH μ q / momR μ q), curve_bound hs hq hu]

theorem stronger88 (hr : 0 < momR μ q) :
    sharpR q (momR μ q) + gain q (momR μ q) (momH μ q) +
      q^2*(1+q)*momH μ q ^ 2 / momR μ q ≤ detAt (transform μ) q := by
  apply le_trans _ (bound88_with_slack hs hq hu)
  apply add_le_add_left
  rw [show q^2*(1+q)*momH μ q ^ 2 / momR μ q =
      q*(1+q)/2 * (2*q * momH μ q ^ 2 / momR μ q) by ring]
  exact mul_le_mul (transform_lower hs hq hu) (curvature_gain hs hq hu hr)
    (by positivity) (transform_pos hs hq hu).le

end

theorem Profile.stronger88 {D : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Profile D ν) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < mStar D q) :
    sharpR q (mStar D q) + gain q (mStar D q) (mStar D q - mStar D (q+1)) +
      q^2*(1+q)*(mStar D q - mStar D (q+1))^2 / mStar D q ≤ detAt (P ν) q := by
  obtain ⟨μ,hμ,hs,_,hm,hp⟩ := h.representation
  rw [detAt_congr hq hp, hm q hq, hm (q+1) (by linarith), ← moment_diff hs hq]
  rw [hm q hq] at hr
  exact Planar.stronger88 hs hq hu hr

theorem positive_extra {q r H : ℝ} (hq : 0 < q) (hr : 0 < r) (hh : 0 < H) :
    0 < q^2*(1+q)*H^2/r := by positivity

end Planar
