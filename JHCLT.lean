import JHFiniteExample
import JHNormalThird
import JHDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem U_raw_prob (n : ℕ) : IsProbabilityMeasure ((raw n).map (U n)) :=
  isProbabilityMeasure_map (U_meas n).aemeasurable

theorem U_clt :
    Tendsto (fun n => asProb ((raw n).map (U n)) (U_raw_prob n)) atTop
      (𝓝 (asProb QE.normal QE.normal_prob)) := by
  apply weak_of_cdf
  intro t
  rw [QE.normal_cdf]
  apply (F_limit t).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [map_measureReal_apply (U_meas n) measurableSet_Iic,← U_cdf hn]
  rfl

theorem normal_no_atom (t : ℝ) : QE.normal {t} = 0 :=
  (withDensity_absolutelyContinuous _ _) (measure_singleton t)

theorem below_cdf_limit (t x : ℝ) : Tendsto
    (fun n => (below n t).real {z | U n z ≤ x}) atTop (𝓝 ((normalBelow t).real (Iic x))) := by
  have hm : (normalBelow t).real (Iic x) = QC.Phi (min x t) / QC.Phi t := by
    rw [normalBelow,HR.given,Measure.real,Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Iic,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,← Measure.real,← Measure.real,
      QE.normal_cdf,QE.normal_cdf,div_eq_inv_mul]
  rw [hm]
  apply ((F_limit _).div (F_limit t) (phi_pos t).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : {z | U n z ≤ x} ∩ {z | S n z ≤ cut n t} = {z | U n z ≤ min x t} := by
    ext z
    simp only [mem_inter_iff,mem_setOf_eq,le_min_iff,← cut_iff hn]
  change F n ((n:ℝ)+Real.sqrt n * min x t) / F n ((n:ℝ)+Real.sqrt n*t) = _
  symm
  rw [← U_cdf hn,below,Measure.real,Measure.smul_apply,
    Measure.restrict_apply (measurableSet_le (U_meas n) measurable_const),he,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,← Measure.real,← Measure.real,
    div_eq_inv_mul]
  rfl

theorem below_mean_limit (t : ℝ) : Tendsto
    (fun n => ∫ z, U n z ∂below n t) atTop (𝓝 (∫ x, x ∂normalBelow t)) := by
  rw [normalBelow_int,G_below,neg_div]
  apply (drop_limit t).neg.congr'
  filter_upwards [eventually_gt_atTop 0,cut_pos t] with n hn ha
  letI := below_prob hn ha
  unfold U
  rw [integral_div,integral_sub (below_sum_int hn ha) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,(finite_mean_var hn ha).1,
    hnDrop,QF.dropMean,← neg_div,neg_sub]

theorem below_second_limit (t : ℝ) : Tendsto
    (fun n => ∫ z, U n z^2 ∂below n t) atTop (𝓝 (∫ x, x^2 ∂normalBelow t)) := by
  have he := (wn_limit t).add ((below_mean_limit t).pow 2)
  rw [← normalBelow_var,sub_add_cancel] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0,cut_pos t] with n hn ha
  rw [← finite_var hn ha,sub_add_cancel]

end Planar.JH
