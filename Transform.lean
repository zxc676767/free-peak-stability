import Sharp
import Legacy
import Point
import Model

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
open Delta

def transform (μ : Measure ℝ) (q : ℝ) :=
  1 - (1-q)*momR μ q - q*(1-q)*(momH μ q + minMoment μ q/2)

def low (x : ℝ × ℝ) := min x.1 x.2

theorem low_meas : Measurable low := measurable_fst.min measurable_snd
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}

theorem low_mem (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ x ∂μ.prod μ, low x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [prod_support hs] with z hz
  exact ⟨le_min hz.1.1 hz.2.1, (min_le_left _ _).trans hz.1.2⟩

theorem momH_int (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun t : ℝ => t^q * (1-t)) μ := by
  apply ((momR_integrable hs hq).sub (momR_integrable hs (by linarith : 0 < q+1))).congr
  filter_upwards [hs] with t h
  simp only [Pi.sub_apply]
  rw [Real.rpow_add_one' h.1 (by linarith : q+1 ≠ 0)]
  ring

theorem transform_eq (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    transform μ q = 1 - (∫ t, F q t ∂μ) - ∫ z, G q (low z) ∂μ.prod μ := by
  have hf : (∫ t, F q t ∂μ) = (1-q)*momR μ q + q*(1-q)*momH μ q := by
    unfold momR momH
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((momR_integrable hs hq).const_mul _) ((momH_int hs hq).const_mul _)]
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    ring
  have hg : (∫ z, G q (low z) ∂μ.prod μ) = (q*(1-q)/2)*minMoment μ q := by
    unfold minMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold G low
    ring
  rw [hf,hg,transform]
  ring

theorem H_upper (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1) :
    q*momH μ q ≤ 1-momR μ q := by
  have he : (1:ℝ) = ∫ _ : ℝ, (1:ℝ) ∂μ := by simp
  unfold momH momR
  rw [← integral_const_mul, show 1 - (∫ t : ℝ, t^q ∂μ) = (∫ t : ℝ, 1 - t^q ∂μ) by
    rw [integral_sub (integrable_const _) (momR_integrable hs hq), ← he]]
  apply integral_mono_ae ((momH_int hs hq).const_mul q)
    (show Integrable (fun t : ℝ => 1 - t^q) μ from (integrable_const _).sub (momR_integrable hs hq))
  filter_upwards [hs] with t h
  exact le_trans (by
    rw [← mul_assoc, mul_comm q, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hq.le (sub_nonneg.mpr h.2))
      (Real.rpow_le_one h.1 h.2 hq.le)) (one_sub_rpow_lower h hq hu)

theorem transform_pos (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1) :
    0 < transform μ q := by
  have hr := momR_mem hs hq
  have ht : minMoment μ q ≤ 1 :=
    (minMoment_bound hs hq hu).trans (by nlinarith [hr.1, hr.2])
  have h1 := mul_le_mul_of_nonneg_left (H_upper hs hq hu) (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hq.le (sub_nonneg.mpr hu))
  unfold transform
  nlinarith [sq_nonneg q]

theorem U_gap (μ : Measure ℝ) (q : ℝ) :
    U q (momR μ q) - transform μ q = q*(1-q)*momW μ q/2 := by
  unfold U transform momW
  ring

theorem endpoints_fixed (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1)
    (he : ∀ᵐ t ∂μ, t = 0 ∨ t = 1) (hq : 0 < q) :
    momR μ q = momR μ 1 ∧ transform μ q = U q (momR μ 1) := by
  have hr : momR μ q = momR μ 1 := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rcases ht with h|h
    · rw [h,Real.zero_rpow hq.ne',Real.zero_rpow one_ne_zero]
    · rw [h,Real.one_rpow, Real.one_rpow]
  have hw := U_gap μ q
  rw [endpoints_zero hs hq he,hr] at hw
  exact ⟨hr,by linarith⟩

theorem endpoints_det (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1)
    (he : ∀ᵐ t ∂μ, t = 0 ∨ t = 1) (hq : 0 < q) :
    detAt (transform μ) q = sharpR q (momR μ q) := by
  rw [(endpoints_fixed hs he hq).1,
    detAt_congr (P := transform μ) (Q := fun v => U v (momR μ 1)) hq
      (fun _ hv => (endpoints_fixed hs he hv).2), uniform_det]

end Planar
