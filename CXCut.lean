import CXMoments
/-! The correction term in removal of exponential noise. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem cut_kernel (u a : ℝ) :
    (∫ v, cut u (a+v) ∂noise) = max (a-u) 0 := by
  rcases le_or_gt a u with h|h
  · have he : (fun t => k a t * cut u t) = fun t =>
        Real.exp a * (Ioi u).indicator (fun t => Real.exp (-t)*(t-u-1)) t := by
      ext t
      by_cases ht : u < t
      · simp only [cut,if_pos ht,k,if_pos (h.trans ht.le),
          indicator_of_mem (show t ∈ Ioi u from ht)]
        rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
      · simp [cut,ht,indicator]
    rw [← k_integral, he,integral_const_mul,integral_indicator measurableSet_Ioi,
      (tail_moment u).2,mul_zero,max_eq_right (sub_nonpos.mpr h)]
  · have he : (fun v => cut u (a+v)) =ᵐ[noise] fun v => v + (a-u-1) := by
      filter_upwards [noise_nonneg] with v hv
      rw [cut, if_pos (by linarith : u < a+v)]
      ring
    rw [integral_congr_ae he,integral_add noise_first (integrable_const _),noise_mean,
      integral_const,measureReal_univ_eq_one,one_smul,max_eq_left (sub_nonneg.mpr h.le)]
    ring

theorem unlift_call (hx : Measurable X) (hi : Integrable X μ) (u : ℝ) :
    (∫ t,p μ X t * cut u t) = ∫ x,max (X x-u) 0 ∂μ := by
  have hm : Measurable (cut u) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have hc := (weighted_iff hx hm).mp (cut_int (p_int μ hx) (p_mom hx hi) u)
  rw [weighted hx hm hc,integral_prod (fun z => cut u (Z X z)) hc]
  simp only [Function.comp_apply,Z,cut_kernel]

theorem lift_call (hx : Measurable X) (hi : Integrable X μ) (u : ℝ) :
    (∫ t,p μ X t * max (t-u) 0) = ∫ z,max (Z X z-u) 0 ∂μ.prod noise :=
  weighted hx (φ:=fun t => max (t-u) 0) (by fun_prop)
    (((Z_int hi).sub (integrable_const u)).sup (integrable_const 0))

theorem call_diff (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable X μ) (hj : Integrable Y ν) (u : ℝ) :
    (∫ t,(p ν Y t-p μ X t) * cut u t) =
        (∫ y,max (Y y-u) 0 ∂ν) - ∫ x,max (X x-u) 0 ∂μ ∧
    (∫ t,(p ν Y t-p μ X t) * max (t-u) 0) =
        (∫ y,max (Z Y y-u) 0 ∂ν.prod noise) - ∫ x,max (Z X x-u) 0 ∂μ.prod noise := by
  simp_rw [sub_mul]
  rw [integral_sub (cut_int (p_int ν hy) (p_mom hy hj) u)
       (cut_int (p_int μ hx) (p_mom hx hi) u),
    integral_sub (call_int (p_int ν hy) (p_mom hy hj) u)
       (call_int (p_int μ hx) (p_mom hx hi) u),
    unlift_call hx hi,unlift_call hy hj,lift_call hx hi,lift_call hy hj]
  exact ⟨rfl,rfl⟩

end Planar.CX
