import QYBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

theorem power_interval {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    (∫ u in Ioo (0:ℝ) 1, f u) =
      ∫ t in Ioo (0:ℝ) 1, (p*t^(p-1))*f (t^p) := by
  have e := integral_comp_rpow_Ioi_of_pos (g:=(Iio (1:ℝ)).indicator f) hp
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio] at e
  rw [← e,← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [smul_eq_mul]
  by_cases h : t < 1
  · rw [indicator_of_mem (show t ∈ Iio (1:ℝ) from h),
      indicator_of_mem (show t^p ∈ Iio (1:ℝ) from Real.rpow_lt_one ht'.le h hp)]
  · rw [indicator_of_not_mem (show t ∉ Iio (1:ℝ) from h),
      indicator_of_not_mem (show t^p ∉ Iio (1:ℝ) from
        not_lt.mpr (Real.one_le_rpow (le_of_not_gt h) hp.le)),mul_zero]

theorem V_inverse (hq : 0 < q) (ht : 0 < t) : V q (t^(q+1)) = t := by
  rw [V,one_div, Real.rpow_rpow_inv ht.le (by positivity)]

theorem piLaw_integral (hq : 0 < q) (hf : Measurable f) :
    (∫ t, f t ∂piLaw q) = piM q f := by
  rw [piLaw,integral_map (V_meas q).aemeasurable hf.aestronglyMeasurable,unitM,
    power_interval (by positivity : 0 < q+1),piM]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [V_inverse hq ht.1,add_sub_cancel_right]

theorem piLaw_apply (hq : 0 < q) {A : Set ℝ} (hA : MeasurableSet A) :
    (piLaw q).real A = ∫ t in A ∩ Ioo (0:ℝ) 1, (q+1)*t^q := by
  rw [← integral_indicator_one hA,piLaw_integral hq (f:=A.indicator 1) (measurable_const.indicator hA)]
  unfold piM
  have e (t : ℝ) : (q+1)*t^q*A.indicator (1 : ℝ → ℝ) t =
      A.indicator (fun t => (q+1)*t^q) t := by
    by_cases ht : t ∈ A <;> simp [ht]
  simp_rw [e]
  rw [setIntegral_indicator hA,inter_comm]

theorem distortion_integral (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ u in Ioo (0:ℝ) 1, (Compare.alpha q*u^(Compare.alpha q-1))*f (V q u)) =
    rho q f := by
  rw [power_interval (by positivity : 0 < q+1),rho]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hq' : 0 < q+1 := by positivity
  have hpow : (q+1)*(Compare.alpha q-1) = -1 := by
    unfold Compare.alpha
    field_simp
  rw [V_inverse hq ht.1,add_sub_cancel_right,← Real.rpow_mul ht.1.le,hpow,
    Real.rpow_neg_one,Real.rpow_sub ht.1,Real.rpow_one,Compare.alpha]
  have ht' := ht.1
  field_simp
  ring

end Planar.QY

