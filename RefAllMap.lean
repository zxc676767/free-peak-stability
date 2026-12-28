import RefAllCone
import RefAllTilt

/-! Exact information law of the radial density. We compare the two
exponentially weighted measures on half-lines before cancelling the
weight, so the density normalization follows from the distribution. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.Ref
open Dimension Center
variable {n : ℕ} {s d : ℝ}

def peak (n : ℕ) (s : ℝ) :=
  normC n s / volume.real (Metric.ball (0 : Space n) 1)

theorem ball_pos (n : ℕ) : 0 < volume.real (Metric.ball (0 : Space n) 1) :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne

theorem peak_pos (hs : 0 < 1+(n:ℝ)*s) : 0 < peak n s :=
  div_pos (tilted_exact hs).1 (ball_pos n)

theorem cone_meas (n : ℕ) (s d : ℝ) : Measurable (information (@cone s d n)) :=
  (measurable_const.div (cone_continuous n s d).measurable).log

theorem cone_cdf (n : ℕ) (s : ℝ) (hd : 0 < d) (y : ℝ) :
    weighted ((sampling (@cone s d n)).map (information (cone s d))) (Iic y) =
    ENNReal.ofReal d * volume (Metric.closedBall (0 : Space n) (T s y)) := by
  let f := @cone s d n
  have hm : Measurable (fun x => ENNReal.ofReal (trunc y (information f x))) :=
    ((Real.measurable_exp.indicator measurableSet_Iic).comp (cone_meas n s d)).ennreal_ofReal
  rw [weighted_cdf _ (cone_meas _ _ _), sampling,
      lintegral_withDensity_eq_lintegral_mul _ (cone_continuous n s d).measurable.ennreal_ofReal hm,
      ← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
      ← cone_level n s hd y]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,indicator,trunc,mem_inter_iff,mem_setOf_eq,mem_Iic,positive]
  by_cases h : 0 < cone s d x
  · simp only [h,and_true]
    by_cases hx : information (cone s d) x ≤ y
    · rw [if_pos hx,if_pos hx, ← ENNReal.ofReal_mul h.le,information,cone_peak n s hd,
          Real.exp_log (div_pos hd h),mul_div_cancel₀ _ h.ne']
    simp [f,hx]
  · simp [h,ENNReal.ofReal_eq_zero.mpr (not_lt.mp h)]

theorem cone_map (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (sampling (@cone s (peak n s) n)).map (information (cone s (peak n s))) =
      (cube n).map (W n s) := by
  apply weighted_identifies
  intro y
  rw [cone_cdf n s (peak_pos hs)]
  rcases lt_trichotomy y 0 with hy|hy|hy
  · have ht : T s y < 0 := (T_strict s hy).trans_eq (T_zero s)
    rw [Metric.closedBall_eq_empty.mpr ht,measure_empty,mul_zero,weighted_W_zero hn hs hy.le]
  · subst y
    rw [T_zero,Measure.addHaar_closedBall volume _ le_rfl,
      show Module.finrank ℝ (Space n) = n by simp [Space],zero_pow hn.ne',
      ENNReal.ofReal_zero,zero_mul,mul_zero,weighted_W_zero hn hs le_rfl]
  have he : (∫ x, trunc y (W n s x) ∂cube n) = normC n s * T s y ^ n :=
    (trunc_integral n s y).trans ((tilted_exact hs).2 y hy)
  rw [weighted_W, he,Measure.addHaar_closedBall volume _ (T_pos s hy).le,
    show Module.finrank ℝ (Space n) = n by simp [Space]]
  have hv : ENNReal.ofReal (volume.real (Metric.ball (0:Space n) 1)) =
      volume (Metric.ball (0:Space n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  rw [← hv,← ENNReal.ofReal_mul (pow_nonneg (T_pos s hy).le _),
    ← ENNReal.ofReal_mul (peak_pos hs).le]
  congr 1
  rw [peak]
  have h := ball_pos n
  field_simp
  ring

end Planar.Ref
