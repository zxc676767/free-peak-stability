import JYBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

def continuousPart (n : ℕ) (s : ℝ) (R : ℝ → ℝ) :=
  (U_law n s).withDensity (fun t => ENNReal.ofReal (ell n s R t))

def radialMeasure (n : ℕ) (s : ℝ) (R : ℝ → ℝ) :=
  ENNReal.ofReal (R 0 ^ n) • Measure.dirac 0 + continuousPart n s R

theorem continuous_weight (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+(n:ℝ)*s) (y : ℝ) :
    (∫⁻ t, ENNReal.ofReal (Ref.trunc y (BP.time s t)) ∂continuousPart n s R) =
    ∫⁻ t in Ioc 0 (T s y), ENNReal.ofReal (slopeN n R t) := by
  have hm : Measurable (fun t => ENNReal.ofReal (Ref.trunc y (BP.time s t))) :=
    ((Real.measurable_exp.indicator (measurableSet_Iic (a:=y))).comp (time_meas s)).ennreal_ofReal
  have he := (ell_meas hr hs).ennreal_ofReal
  rw [continuousPart,lintegral_withDensity_eq_lintegral_mul _ he hm,
    U_law]
  simp only [Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _
      ((radial_meas n s).mul (psi_meas s)).ennreal_ofReal (he.mul hm),
    ← Measure.restrict_restrict_of_subset (interval_initial s y),← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (interval_meas s)] with t ht
  simp only [Pi.mul_apply,Ref.trunc,indicator,mem_Iic,time_le ht,mem_Ioc,ht.1,true_and]
  split
  · rw [psi,← ENNReal.ofReal_mul (ell_nn hr hs t),
      ← ENNReal.ofReal_mul (mul_nonneg (radial_nn hs ht.1) (Real.exp_pos _).le),
      mul_mul_mul_comm,mul_comm (radial n s t),ell_radial hs ht,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  · simp

theorem radial_weight (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+(n:ℝ)*s) (y : ℝ) :
    weighted ((radialMeasure n s R).map (BP.time s)) (Iic y) =
    (if 0 ≤ y then ENNReal.ofReal (R 0 ^ n) else 0) +
      ∫⁻ t in Ioc 0 (T s y), ENNReal.ofReal (slopeN n R t) := by
  rw [weighted_cdf _ (time_meas s),radialMeasure,lintegral_add_measure,
    lintegral_smul_measure,lintegral_dirac,continuous_weight hr hs]
  have ht : BP.time s 0 = 0 := by simpa only [T_zero] using time_T s 0
  by_cases hy : 0 ≤ y <;> simp [ht,Ref.trunc,hy]

end Planar.JY
