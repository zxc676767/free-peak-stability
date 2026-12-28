import JZLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JZ
open QP Dimension
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ}


variable [IsProbabilityMeasure ν]

theorem info_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ∀ᵐ x ∂sampling (euclidean p),
      information (euclidean p) x = info p (coords n x) + Real.log (M (euclidean p)) := by
  filter_upwards [(sampling_mp h).quasiMeasurePreserving.ae h.pos] with x hx
  rw [information,Real.log_div (law h hc).M_eq.1.ne' (show euclidean p x ≠ 0 from hx.ne'),info]
  unfold euclidean
  ring

theorem mean_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    BL.mean (euclidean p) = entropy ν p + Real.log (M (euclidean p)) := by
  letI := (law h hc).sampling_prob
  have hi : Integrable (fun x => info p (coords n x)) (sampling (euclidean p)) :=
    ((sampling_mp h).integrable_comp h.finite.1).mpr h.finite
  rw [BL.mean,integral_congr_ae (info_eq h hc),integral_add hi (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,(sampling_mp h).integral_comp',entropy]

theorem centered_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ∀ᵐ x ∂sampling (euclidean p),
      centered ν p (coords n x) = information (euclidean p) x - BL.mean (euclidean p) := by
  filter_upwards [info_eq h hc] with x hx
  rw [centered,hx,mean_eq h hc,add_sub_add_right_eq_sub]

theorem central_moments (h : QP.Density ν p) (hc : UpperSemicontinuous p) (k : ℕ) :
    (∫ z, centered ν p z ^ k ∂ν) =
      ∫ x, (information (euclidean p) x - BL.mean (euclidean p)) ^ k ∂sampling (euclidean p) := by
  rw [← (sampling_mp h).integral_comp']
  apply integral_congr_ae
  filter_upwards [centered_eq h hc] with x hx
  rw [hx]

theorem variance_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    QP.variance ν p = BL.variance (euclidean p) := central_moments h hc 2

theorem std_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ∀ᵐ x ∂sampling (euclidean p), std ν p (coords n x) = QC.standardized (euclidean p) x := by
  filter_upwards [centered_eq h hc] with x hx
  rw [std,QC.standardized,hx,variance_eq h hc]

theorem std_law_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    stdLaw ν p = (sampling (euclidean p)).map (QC.standardized (euclidean p)) := by
  calc
    _ = ((sampling (euclidean p)).map (coords n)).map (std ν p) := by rw [(sampling_mp h).map_eq];rfl
    _ = _ := by
      rw [Measure.map_map h.std_meas (coords n).measurable]
      exact Measure.map_congr (std_eq h hc)

theorem cdf_eq (h : QP.Density ν p) (hc : UpperSemicontinuous p) (t : ℝ) :
    (stdLaw ν p).real (Iic t) = QC.cdf (euclidean p) t := by
  have hm : Measurable (QC.standardized (euclidean p)) :=
    (((measurable_const.div (law h hc).usc.measurable).log).sub measurable_const).div_const _
  rw [std_law_eq h hc,map_measureReal_apply hm measurableSet_Iic]
  rfl

end Planar.JZ
