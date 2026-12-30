import Z8AMix
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


variable {α : ℝ}

/-- Exponential tilting of the extremal quantile gives the sum of two exponentials
(including one with zero slope) on the interior of its support. -/
theorem shape_wf (ha : 0 < a) (hc : 0 < c) (hp : 0 < α) (hy : y ∈ Ico (0:ℝ) 1) (t : ℝ) :
    tiltCDF unitM (wf a t c) α (t+c*y) =
      Real.exp (α*t-a)/(a+α*c) * (α*c + a * Real.exp ((a+α*c)*y)) := by
  have he : (fun u => α * wf a t c u) = wf a (α*t) (α*c) := by ext;unfold wf; ring
  rw [tiltCDF,he,mul_add,← mul_assoc α c,wf_tilt ha (mul_pos hp hc) hy]

theorem strict_wf (ha : 0 < a) (hc : 0 < c) (hp : 0 < α) (t : ℝ) :
    tiltCDF unitM (wf a t c) α (t+c*(1/2)) ^ 2 <
      tiltCDF unitM (wf a t c) α (t+c*(1/4)) *
        tiltCDF unitM (wf a t c) α (t+c*(3/4)) := by
  have h₁ : (1/4:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have h₂ : (1/2:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have h₃ : (3/4:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  rw [shape_wf ha hc hp h₁,shape_wf ha hc hp h₂,shape_wf ha hc hp h₃,
    mul_pow,mul_mul_mul_comm (Real.exp _ / _),← pow_two]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  let x := Real.exp ((a+α*c)*(1/4))
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
  have hy : Real.exp ((a+α*c)*(1/2)) = x^2 := by
    unfold x
    rw [pow_two,← Real.exp_add];congr 1;ring
  have hz : Real.exp ((a+α*c)*(3/4)) = x^3 := by
    unfold x
    rw [pow_succ,pow_two,← Real.exp_add,← Real.exp_add];congr 1;ring
  rw [hy,hz]
  change (α*c + a*x^2)^2 < (α*c + a*x)*(α*c + a*x^3)
  linarith only [mul_pos (show 0 < α*c*a*x by have := zero_lt_one.trans hx;positivity)
    (sq_pos_of_pos (sub_pos.mpr hx))]

theorem tilt_q (hf : Law 0 f) (α y : ℝ) :
    tiltCDF (sampling f) (QC.standardized f) α y =
    tiltCDF unitM (quantile (law f)) α y := by
  letI := prob hf
  let g := fun z : ℝ => if α*z ≤ α*y then Real.exp (α*z) else 0
  have hm : Measurable g := by
    exact Measurable.ite (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
      (measurable_const.mul measurable_id).exp measurable_const
  rw [tiltCDF,tiltCDF,tilt,tilt,
    ← integral_indicator (measurableSet_le (measurable_const.mul (std_meas hf)) measurable_const),
    ← integral_indicator (measurableSet_le (measurable_const.mul (quantile_meas _)) measurable_const)]
  change (∫ x,g (QC.standardized f x) ∂sampling f) = ∫ u,g (quantile (law f) u) ∂unitM
  rw [← integral_map (quantile_meas _).aemeasurable hm.aestronglyMeasurable,
    (quantile_mp _).map_eq,law,integral_map (std_meas hf).aemeasurable hm.aestronglyMeasurable]

theorem exclude (_hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ¬ ∀ᵐ u ∂unitM, quantile (law f) u - t = c * Z8C.cap a u := by
  intro h
  let α := Real.sqrt (BL.variance f)
  have hp : 0 < α := Real.sqrt_pos.mpr hv
  have hi (x : ℝ) :
      tiltCDF (sampling f) (QC.standardized f) α x = tiltCDF unitM (wf a t c) α x := by
    rw [tilt_q hf,tiltCDF,tiltCDF,tilt,tilt,
      ← integral_indicator (measurableSet_le (measurable_const.mul (quantile_meas _)) measurable_const),
      ← integral_indicator (measurableSet_le (measurable_const.mul (wf_meas _ _ _)) measurable_const)]
    apply integral_congr_ae
    filter_upwards [h] with u hu
    have he : quantile (law f) u = wf a t c u := by unfold wf;linarith
    simp [indicator,he]
  have e := mix_weighted hf hv hp le_rfl
    (show ((t+c*(1/4))+(t+c*(3/4)))/2=t+c*(1/2) by ring)
  simp_rw [hi] at e
  exact (strict_wf ha hc hp t).not_le e

end Planar.Z8A