import HRGamma
import RefAllTilt

/-! Tilted cumulative masses for the gamma law truncated from above. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open HD
variable {n : ℕ} {a t : ℝ}

theorem low_weighted (n : ℕ) (ha : 0 < a) :
    Ref.weighted (kernelLaw n (Ioc 0 a) (HD.G n a)) =
      ((volume : Measure ℝ).restrict (Ioc 0 a)).withDensity
        (fun x => ENNReal.ofReal (x^n / HD.G n a)) := by
  rw [Ref.weighted,kernelLaw,← withDensity_mul _
    (((w_cont n).measurable.div_const _).ennreal_ofReal) Real.measurable_exp.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  have hp : 0 < t := ht.1
  have hG := G_pos n ha
  rw [Pi.mul_apply,w,← ENNReal.ofReal_mul (by positivity),
    div_mul_eq_mul_div,mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem low_weighted_cdf (n : ℕ) (ha : 0 < a) (ht : 0 < t) :
  Ref.weighted (kernelLaw n (Ioc 0 a) (HD.G n a)) (Iic t) =
  ENNReal.ofReal (((min t a)^(n+1)) / (((n:ℝ)+1)*HD.G n a)) := by
  have hp := lt_min ht ha
  have hi : Integrable (fun x : ℝ => x^n) (volume.restrict (Ioc 0 (min t a))) :=
    ((continuous_id.pow n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hG := G_pos n ha
  rw [low_weighted n ha,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict
    measurableSet_Iic,inter_comm,Ioc_inter_Iic,min_comm,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)]
  · rw [integral_div,← intervalIntegral.integral_of_le hp.le,integral_pow,
      zero_pow (Nat.succ_ne_zero _),sub_zero,div_mul_eq_div_div]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact div_nonneg (pow_nonneg ht.1.le _) hG.le

theorem low_weighted_empty (n : ℕ) (ha : 0 < a) (ht : t ≤ 0) :
    Ref.weighted (kernelLaw n (Ioc 0 a) (HD.G n a)) (Iic t) = 0 := by
  rw [low_weighted n ha,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    Ioc_eq_empty_of_le (inf_le_right.trans ht),Measure.restrict_empty,lintegral_zero_measure]

end Planar.HR
