import Z8FDensity
import Z8FInt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F
open ND Dimension CX Z7
set_option maxHeartbeats 900000
variable {n : ℕ} {f : Space n → ℝ} {a b c u v t x y z w r : ℝ} {g : ℝ → ℝ}


def left (f : Space n → ℝ) (t : ℝ) := (law f).real (Iio t)

def right (f : Space n → ℝ) (t : ℝ) := (law f).real (Ioi t)

theorem left_eq (hf : Law 0 f) : left f = MT.headInt (rho f) := by
  ext t
  rw [left,law_set hf measurableSet_Iio,MT.headInt,integral_Iic_eq_integral_Iio]

theorem right_eq (hf : Law 0 f) : right f = MT.tailInt (rho f) := by
  ext t
  exact law_set hf measurableSet_Ioi

theorem left_cdf (hf : Law 0 f) (t : ℝ) : left f t = cdf (law f) t := by
  letI := prob hf
  rw [left_eq hf,MT.headInt,cdf_eq_real,law_set hf measurableSet_Iic]

theorem sides_sum (hf : Law 0 f) (t : ℝ) : left f t + right f t = 1 := by
  letI := hf.sampling_prob
  rw [left_eq hf,right_eq hf,MT.headInt,MT.tailInt,
    intervalIntegral.integral_Iic_add_Ioi (rho_int hf).integrableOn (rho_int hf).integrableOn,
    integral_congr_ae (rho_ae hf), CX.p_mass _ (info_meas hf)]

theorem left_mix (hn : 0 < n) (hf : Law 0 f) : Mix (left f) := by
  have he : left f = fun t => ∫ u in Iio t, rho f u :=
    funext fun _ => law_set hf measurableSet_Iio
  rw [he]
  apply Mix.int (rho_mix hn hf) (rho_meas hf) (rho_int hf) (rho_nn f) (rho_bd hf)
    (D:=Iio) (fun _ => measurableSet_Iio)
  intro a b x y u v ha hb hu hv
  exact add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)

theorem right_mix (hn : 0 < n) (hf : Law 0 f) : Mix (right f) := by
  rw [right_eq hf]
  unfold MT.tailInt
  apply Mix.int (rho_mix hn hf) (rho_meas hf) (rho_int hf) (rho_nn f) (rho_bd hf)
    (D:=Ioi) (fun _ => measurableSet_Ioi)
  intro a b x y u v ha hb hu hv
  exact add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)

theorem left_deriv (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    HasDerivAt (left f) (rho f t) t := by
  rw [left_eq hf]
  exact MT.head_deriv (rho_int hf) (rho_cont hn hf ht)

theorem right_deriv (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) :
    HasDerivAt (right f) (-rho f t) t := by
  rw [right_eq hf]
  exact MT.tail_deriv (rho_int hf) (rho_cont hn hf ht)

theorem left_nn (f : Space n → ℝ) (t : ℝ) : 0 ≤ left f t := measureReal_nonneg
theorem right_nn (f : Space n → ℝ) (t : ℝ) : 0 ≤ right f t := measureReal_nonneg

theorem left_pos (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) : 0 < left f t := by
  apply lt_of_not_ge
  intro he
  have h : IsLocalMin (left f) t := Eventually.of_forall fun u => he.trans (left_nn f u)
  exact (rho_pos hn hf ht).ne' (h.hasDerivAt_eq_zero (left_deriv hn hf ht))

theorem right_pos (hn : 0 < n) (hf : Law 0 f) (ht : 0 < t) : 0 < right f t := by
  apply lt_of_not_ge
  intro he
  have h : IsLocalMin (right f) t := Eventually.of_forall fun u => he.trans (right_nn f u)
  exact (neg_ne_zero.mpr (rho_pos hn hf ht).ne') (h.hasDerivAt_eq_zero (right_deriv hn hf ht))

theorem unlift (hf : Law 0 f) (ht : 0 < t) :
    (sampling f).real {x | information f x ≤ t} = left f t + rho f t := by
  letI := hf.sampling_prob
  have he : (fun x => k (information f x) t) =
      fun x => min 1 (Real.exp (information f x-t)) - BL.tail t (information f x) := by
    ext x
    simp only [k, BL.tail]
    rcases le_or_gt (information f x) t with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h),min_eq_right
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)),sub_zero]
    rw [if_neg (not_le.mpr h),if_pos h,min_eq_left
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h.le)),sub_self]
  have hu := info_meas hf
  rw [rho, indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),p_eq hu,he,
      integral_sub (Z7.survival_integrable hu _) (BL.tail_int hu _),
      Z7.survival_integral hu,Z7.tail_integral hu,left_cdf hf,law]
  ring

end Planar.Z8F