import CenterBound
import DimensionAnalytic

/-! Specialize the centered estimate to the original density.
Only the centered convex order comes from the earlier section.
The law has total mass one, and the integrability of information
is a consequence of bounded height and finite support volume. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Planar.Dimension
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

def sampling (f : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

def information (f : Space n → ℝ) (x : Space n) := Real.log (M f / f x)

theorem Density.sampling_prob (h : Density s f) : IsProbabilityMeasure (sampling f) := by
  constructor
  rw [sampling, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (Filter.Eventually.of_forall h.nonneg),
    h.mass, ENNReal.ofReal_one]

theorem Density.information_integrable (h : Density s f) (hs : 0 < s) :
    Integrable (information f) (sampling f) := by
  have hm : MeasurableSet (positive f) := measurableSet_lt measurable_const h.usc.measurable
  have hi : Integrable ((positive f).indicator (fun _ => M f)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr (Or.inr (h.support_finite hs)))
  have hy : Measurable (information f) :=
    (measurable_const.div h.usc.measurable).log
  rw [sampling,integrable_withDensity_iff_integrable_smul' h.usc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]
  refine hi.mono' (h.usc.measurable.mul hy).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : 0 < f x
  · rw [indicator_of_mem (show x ∈ positive f from hx), Real.norm_eq_abs,information,
      abs_of_nonneg (mul_nonneg hx.le (Real.log_nonneg
        ((one_le_div hx).mpr ((h.M_eq hs).2.1 x))))]
    calc
      _ ≤ f x * (M f / f x - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (h.M_eq hs).1 hx)) hx.le
      _ ≤ M f := by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one]; linarith
  · rw [indicator_of_not_mem (show x ∉ positive f from hx),
      le_antisymm (le_of_not_gt hx) (h.nonneg x),zero_mul,norm_zero]

theorem Density.centered_exponential (h : Density s f) (hs : 0 < s) (ha : α < 1+s)
    (ho : Center.ConvexOrder (sampling f)
      (fun x => information f x - ∫ y, information f y ∂sampling f)
      (Center.cube n) (fun x => Center.W n s x - Center.mu n s)) :
    let m := ∫ y, information f y ∂sampling f
    Integrable (fun x => Real.exp (α * (information f x - m))) (sampling f) ∧
    (∫ x, Real.exp (α * (information f x - m)) ∂sampling f) ≤
      Real.exp (-α*Center.mu n s) *
        ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  letI := h.sampling_prob
  exact Center.centered_bound (h.information_integrable hs) hs ha ho

end Planar.Dimension
