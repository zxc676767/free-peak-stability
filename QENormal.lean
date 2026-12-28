import QEBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


def normal := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (TG.G x/TG.K))

theorem density_nn (x : ℝ) : 0 ≤ TG.G x/TG.K := div_nonneg (TG.G_pos _).le TG.K_pos.le

theorem density_meas : Measurable (fun x => ENNReal.ofReal (TG.G x/TG.K)) :=
  (TG.G_continuous.div_const _).measurable.ennreal_ofReal

instance normal_prob : IsProbabilityMeasure normal := by
  constructor
  rw [normal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (TG.G_int.div_const TG.K)
      (Eventually.of_forall density_nn),integral_div]
  change ENNReal.ofReal (TG.K/TG.K) = 1
  rw [div_self TG.K_pos.ne',ENNReal.ofReal_one]

theorem normal_cdf (t : ℝ) : normal.real (Iic t) = QC.Phi t := by
  rw [Measure.real,normal,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (TG.G_int.div_const TG.K).integrableOn
      (Eventually.of_forall density_nn),
    ENNReal.toReal_ofReal (integral_nonneg density_nn),integral_div]
  rfl

theorem normal_int (f : ℝ → ℝ) :
    (∫ x, f x ∂normal) = (∫ x, f x * TG.G x) / TG.K := by
  rw [normal,integral_withDensity_eq_integral_toReal_smul
    density_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
  simp only [ENNReal.toReal_ofReal (density_nn _),smul_eq_mul,div_mul_eq_mul_div,
    mul_comm (TG.G _)]

theorem normal_pow_int (n : ℕ) : Integrable (fun x => x^n) normal := by
  rw [normal,integrable_withDensity_iff_integrable_smul' density_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nn _),smul_eq_mul,div_mul_eq_mul_div,
    mul_comm (TG.G _)]
  rw [TG.G_eq]
  apply Integrable.div_const
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ)<1/2) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (-1:ℝ)<n)

end Planar.QE
