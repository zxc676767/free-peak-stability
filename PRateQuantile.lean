import PKTensor
import LDTilt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PRate
open Dimension NP NJ Ref
variable {s c t : ℝ} {B L : ℝ → ℝ} {l : JD.Test PI.Z}

theorem quantile {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {D : ℝ → Set Ω}
    (h : FG.QuantileData μ U D B) (hc : c∈Ioo (-1:ℝ) 1) :
    ∃ t>0, (∫ ω, |1-t*U ω| ∂μ)=B c+c-t*c := by
  obtain ⟨q,hq,hs⟩ := h.split c hc
  have hc' := Ioo_subset_Icc_self hc
  let t := q⁻¹
  have ht : 0<t := inv_pos.mpr hq
  have hm : (∫ ω, U ω ∂μ)=1 := by
    have hh := h.bias 1 (by norm_num)
    rw [h.upper,setIntegral_univ] at hh
    norm_num at hh
    exact hh
  have hi : Integrable (fun ω => 1-t*U ω) μ := (integrable_const (μ:=μ) (1:ℝ)).sub (h.int.const_mul t)
  have he : (∫ ω, |1-t*U ω| ∂μ)=(∫ ω, LB.tilt (D c) c ω*(1-t*U ω)+c*(1-t*U ω) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hs] with ω hω
    by_cases hx : ω∈D c
    · have hh := mul_lt_mul_of_pos_left (hω.1 hx) ht
      rw [show t*q=1 from inv_mul_cancel₀ hq.ne'] at hh
      rw [LB.tilt_on hx,abs_of_pos (sub_pos.mpr hh)]
      ring
    have hh := mul_lt_mul_of_pos_left (hω.2 hx) ht
    rw [show t*q=1 from inv_mul_cancel₀ hq.ne'] at hh
    rw [LB.tilt_off hx,abs_of_neg (sub_neg.mpr hh)]
    ring
  refine ⟨t,ht,?_⟩
  rw [he,integral_add (LB.tilt_mul_int (h.meas _ hc') c hi) (hi.const_mul c),
    LB.tilt_affine h hc',integral_const_mul,integral_sub (integrable_const _)
    (h.int.const_mul t),integral_const_mul,hm,integral_const]
  simp [Measure.real]
  ring

end Planar.PRate