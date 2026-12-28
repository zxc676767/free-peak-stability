import CXTransfer
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Normalization, moments and memorylessness for the added noise. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX

instance noise_prob : IsProbabilityMeasure noise := by
  constructor
  rw [noise,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ici_iff_integrableOn_Ioi.mpr
       (integrableOn_exp_neg_Ioi 0)) (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem noise_nonneg : ∀ᵐ t ∂noise, 0 ≤ t :=
  (ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem noise_nat (m : ℕ) : (∫ u, u^m ∂noise) = (Nat.factorial m : ℝ) := by
  rw [noise_int, integral_Ici_eq_integral_Ioi,← Real.Gamma_nat_eq_factorial,
    Real.Gamma_eq_integral (by positivity : 0 < (m:ℝ)+1),add_sub_cancel_right]
  simp only [Real.rpow_natCast]

theorem noise_int_nat (m : ℕ) : Integrable (fun u => u^m) noise := by
  by_contra h
  have he := noise_nat m
  rw [integral_undef h] at he
  exact (by exact_mod_cast Nat.factorial_pos m : 0 < (Nat.factorial m:ℝ)).ne he

theorem noise_mean : (∫ u, u ∂noise) = 1 := by simpa using noise_nat 1
theorem noise_first : Integrable (fun u => u) noise := by simpa using noise_int_nat 1

theorem tail_shift (b t : ℝ) : k b t * (t-b-1) =
    Real.exp b * (Ici b).indicator (fun u => Real.exp (-u)*(u-b-1)) t := by
  simp only [k,indicator,mem_Ici]
  split
  · rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
  · ring

theorem tail_moment (b : ℝ) : IntegrableOn (fun t => Real.exp (-t)*(t-b-1)) (Ioi b) ∧
    (∫ t in Ioi b, Real.exp (-t)*(t-b-1)) = 0 := by
  have he : (fun u : ℝ => b+u-b-1) = fun u => u-1 := by ext; ring
  have hi := (k_iff b (φ:=fun t => t-b-1) (by fun_prop)).mpr (by
    rw [he]; exact noise_first.sub (integrable_const _))
  have hj := k_integral b (fun t => t-b-1)
  simp_rw [tail_shift] at hi hj
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integral_Ici_eq_integral_Ioi,
    ← integrable_indicator_iff measurableSet_Ici]
  rw [integral_const_mul,integral_indicator measurableSet_Ici,he,
    integral_sub noise_first (integrable_const _),noise_mean,integral_const,
    measureReal_univ_eq_one,one_smul,sub_self] at hj
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos b).ne') _).mp hi,
    (mul_eq_zero.mp hj).resolve_left (Real.exp_pos b).ne'⟩

end Planar.CX
