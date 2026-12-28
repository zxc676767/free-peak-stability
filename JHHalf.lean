import JHCdf
import QENormal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def half := QE.normal.map (fun x => -|x|)
instance half_prob : IsProbabilityMeasure half :=
  isProbabilityMeasure_map (by fun_prop : Measurable (fun x : ℝ => -|x|)).aemeasurable

theorem Phi_neg (t : ℝ) : QC.Phi (-t) = 1-QC.Phi t := by
  rw [QC.Phi,TG.H_neg,sub_div,div_self TG.K_pos.ne',QC.Phi]

theorem half_eq (t : ℝ) : half.real (Iic t) = QC.Phi (min t 0) / (1/2) := by
  rw [half,map_measureReal_apply (by fun_prop) measurableSet_Iic]
  by_cases ht : t < 0
  · have he : (fun x : ℝ => -|x|) ⁻¹' Iic t = Iic t ∪ Ici (-t) := by
      ext x
      simp only [mem_preimage,mem_Iic,mem_union,mem_Ici]
      rw [neg_le,le_abs]
      simp [or_comm]
    have hd : Disjoint (Iic t) (Ici (-t)) :=
      disjoint_left.mpr fun _ hx hy => (not_le_of_gt (show t < -t by linarith)) (hy.trans hx)
    have hm : QE.normal.real (Ici (-t)) = QE.normal.real (Ioi (-t)) :=
      measureReal_congr ((Ioi_ae_eq_Ici (μ:=(volume : Measure ℝ))).symm.filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)))
    rw [he,measureReal_union hd measurableSet_Ici,hm,← compl_Iic,measureReal_compl measurableSet_Iic,
      measureReal_univ_eq_one,QE.normal_cdf,QE.normal_cdf,Phi_neg,min_eq_left ht.le]
    ring
  have he : (fun x : ℝ => -|x|) ⁻¹' Iic t = univ :=
    eq_univ_of_forall fun x => (neg_nonpos.mpr (abs_nonneg x)).trans (not_lt.mp ht)
  rw [he,measureReal_univ_eq_one,min_eq_right (not_lt.mp ht),Phi_zero]
  norm_num

theorem cond_cdf (hn : 0 < n) (t : ℝ) :
    (cond n).real {z | U n z ≤ t} = F n ((n:ℝ)+Real.sqrt n*(min t 0))/F n n := by
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have he : {z | U n z ≤ t} ∩ {z | S n z ≤ n} = {z | U n z ≤ min t 0} := by
    ext z
    simp only [mem_inter_iff,mem_setOf_eq,le_min_iff]
    simp only [U,div_le_iff₀ hp,zero_mul,
      sub_nonpos]
  rw [← U_cdf hn,cond,Measure.real,Measure.smul_apply,
    Measure.restrict_apply (measurableSet_le (U_meas n) measurable_const),he,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (F_pos hn).le,
    Measure.real,div_eq_inv_mul]

theorem half_cdf (t : ℝ) :
    Tendsto (fun n => (cond n).real {z | U n z ≤ t}) atTop (𝓝 (half.real (Iic t))) := by
  rw [half_eq]
  apply ((F_limit _).div F_center (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (cond_cdf hn t).symm

end Planar.JH
