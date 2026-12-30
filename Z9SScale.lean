import Z9SMoment
import Z8FDensity
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


theorem smooth_mean [IsProbabilityMeasure P] (hi : Integrable (fun x => x) P)
    (he : (∫ x, x ∂P) = 0) (w : ℝ) :
    Integrable (fun x => x) (smooth P w) ∧ (∫ x, x ∂smooth P w) = w := by
  have hg : Measurable (fun z : ℝ × ℝ => z.1+w*z.2) := by fun_prop
  have hm : Measurable (fun x : ℝ => x) := measurable_id
  have hx := CX.fst_int hi
  have hy := CX.snd_int P CX.noise_first
  rw [smooth,integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable,
    integral_map hg.aemeasurable hm.aestronglyMeasurable]
  refine ⟨hx.add (hy.const_mul _),?_⟩
  rw [integral_add hx (hy.const_mul _),integral_const_mul,
    integral_fun_fst (fun x : ℝ => x),integral_fun_snd (fun x : ℝ => x),he,CX.noise_mean]
  simp

theorem actual_scale (hv : 0 < BL.variance f) (hb : b = BL.variance f / n)
    (hw : w = 1/Real.sqrt n) (z : Space n) :
    scaled f b z = w*(information f z-BL.mean f) := by
  rw [scaled,QC.standardized,hb,hw,Real.sqrt_div hv.le,←mul_div_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv).ne']
  ring

theorem push_law (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f / n) (hw : w = 1/Real.sqrt n) :
    law f b = ((sampling f).map (information f)).map (fun x => w*(x-BL.mean f)) := by
  rw [law,Measure.map_map (by fun_prop) (CX.info_meas hf)]
  exact congrArg (fun g => (sampling f).map g) (funext (actual_scale hv hb hw))

theorem push_smooth (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f / n) (hw : w = 1/Real.sqrt n) :
    smooth (law f b) w = (Z8F.law f).map (fun x => w*(x-BL.mean f)) := by
  letI := hf.sampling_prob
  have hZ : Measurable (CX.Z (information f)) :=
    ((CX.info_meas hf).comp measurable_fst).add measurable_snd
  have hm : Measurable (fun z : ℝ × ℝ => z.1+w*z.2) := by fun_prop
  have hprod : (law f b).prod CX.noise =
      ((sampling f).prod CX.noise).map (Prod.map (scaled f b) id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map (sampling f) CX.noise (scaled_meas hf b) measurable_id
  rw [smooth,hprod,Measure.map_map hm ((scaled_meas hf b).prodMap measurable_id),
    Z8F.law,Z7.lifted,Measure.map_map (by fun_prop) hZ]
  apply congrArg (fun g => ((sampling f).prod CX.noise).map g)
  ext z
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,CX.Z,actual_scale hv hb hw]
  ring

end Planar.Z9S