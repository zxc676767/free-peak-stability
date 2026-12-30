import Z8FTails
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


theorem lower_set (f : Space n → ℝ) (t z : ℝ) :
    (law f).real {x | z < t-x} = left f (t-z) := by
  rw [left]
  congr 1
  ext x
  simp only [mem_setOf_eq, mem_Iio]
  exact lt_sub_comm

theorem upper_set (f : Space n → ℝ) (t z : ℝ) :
    (law f).real {x | z < x-t} = right f (t+z) := by
  rw [right]
  congr 1
  ext x
  simp only [mem_setOf_eq,mem_Ioi,lt_sub_iff_add_lt,add_comm]

theorem left_exp (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) (z : ℝ) (_hz : 0 ≤ z) :
    (law f).real {x | z < t-x} ≤ left f t * Real.exp (-(rho f t)*z/left f t) := by
  rw [lower_set]
  have h := Mix.tangent (left_mix hn hf) (left_pos hn hf ht) (left_deriv hn hf ht) (t-z)
  rwa [show rho f t*(t-z-t) = -(rho f t)*z by ring] at h

theorem right_exp (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) (z : ℝ) (_hz : 0 ≤ z) :
    (law f).real {x | z < x-t} ≤ right f t * Real.exp (-(rho f t)*z/right f t) := by
  rw [upper_set]
  simpa only [add_sub_cancel_left] using
    Mix.tangent (right_mix hn hf) (right_pos hn hf ht) (right_deriv hn hf ht) (t+z)

theorem left_lower (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) (z : ℝ) (_hz : 0 ≤ z) :
    1-right f t * Real.exp (rho f t*z/right f t) ≤ (law f).real {x | z < t-x} := by
  rw [lower_set]
  have h := Mix.tangent (right_mix hn hf) (right_pos hn hf ht) (right_deriv hn hf ht) (t-z)
  rw [show -rho f t*(t-z-t) = rho f t*z by ring] at h
  linarith only [h,sides_sum hf (t-z)]

theorem left_submult (hn : 0 < n) (hf : Law 0 f) (t z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    left f t * (law f).real {x | z+w < t-x} ≤
      (law f).real {x | z < t-x} * (law f).real {x | w < t-x} := by
  simp only [lower_set]
  simpa only [neg_one_mul,sub_eq_add_neg] using
    Mix.norm (left_mix hn hf) (left_nn f) t (-1) hz hw

theorem right_submult (hn : 0 < n) (hf : Law 0 f) (t z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    right f t * (law f).real {x | z+w < x-t} ≤
      (law f).real {x | z < x-t} * (law f).real {x | w < x-t} := by
  simp only [upper_set]
  simpa only [one_mul] using Mix.norm (right_mix hn hf) (right_nn f) t 1 hz hw

theorem first_int (hn : 0 < n) (hf : Law 0 f) : Integrable id (law f) := by
  letI := hf.sampling_prob
  obtain ⟨hi,_,_⟩ := hf.moments hn (by norm_num : 0 < 1+(n:ℝ)*0)
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (zm (info_meas hf)).aemeasurable).mpr (Z_int hi)

theorem square_int (hn : 0 < n) (hf : Law 0 f) : Integrable (fun x => x^2) (law f) := by
  letI := hf.sampling_prob
  obtain ⟨hi,hj,_⟩ := hf.moments hn (by norm_num : 0 < 1+(n:ℝ)*0)
  exact (integrable_map_measure (by fun_prop) (zm (info_meas hf)).aemeasurable).mpr
    (BL.lift_square hi hj).1

theorem mean (hn : 0 < n) (hf : Law 0 f) : (∫ x, x ∂law f) = BL.mean f + 1 := by
  letI := hf.sampling_prob
  obtain ⟨hi,_,_⟩ := hf.moments hn (by norm_num : 0 < 1+(n:ℝ)*0)
  rw [law,lifted,integral_map (f:=fun x : ℝ => x) (zm (info_meas hf)).aemeasurable measurable_id.aestronglyMeasurable]
  exact Z_mean hi

theorem variance (hn : 0 < n) (hf : Law 0 f) :
    (∫ x, (x - ∫ w,w ∂law f)^2 ∂law f) = BL.variance f + 1 := by
  letI := hf.sampling_prob
  obtain ⟨hi,hj,_⟩ := hf.moments hn (by norm_num : 0 < 1+(n:ℝ)*0)
  rw [law,lifted,integral_map (zm (info_meas hf)).aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop),
    integral_map (f:=fun x : ℝ => x) (zm (info_meas hf)).aemeasurable measurable_id.aestronglyMeasurable]
  exact BL.lift_variance hi hj

theorem right_lower (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) (z : ℝ) (_hz : 0 ≤ z) :
    1-left f t * Real.exp (rho f t*z/left f t) ≤ (law f).real {x | z < x-t} := by
  rw [upper_set]
  have h := Mix.tangent (left_mix hn hf) (left_pos hn hf ht) (left_deriv hn hf ht) (t+z)
  rw [add_sub_cancel_left] at h
  linarith only [h,sides_sum hf (t+z)]

end Planar.Z8F