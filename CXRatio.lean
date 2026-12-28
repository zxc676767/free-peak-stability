import CXArc
import CXMoments
import CXBMean

/-! Moment estimates from the radial quotient. No a priori moment
condition is placed on the unknown information law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Ref
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
variable {n : ℕ} {s c d : ℝ} {F : ℝ → ℝ}

structure Match (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure Ω') (Y : Ω' → ℝ)
    (F : ℝ → ℝ) (n : ℕ) (s c : ℝ) : Prop where
  npos : 0 < n
  scale : 0 < c
  arc : Arc s F
  xm : Measurable X
  ym : Measurable Y
  xn : ∀ᵐ x ∂μ, 0 ≤ X x
  yn : ∀ᵐ y ∂ν, 0 ≤ Y y
  orig : ∀ t > 0, tilt μ X t = F t ^ n
  model : ∀ t > 0, tilt ν Y t = (c*T s t)^n

variable (h : Match μ X ν Y F n s c)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Match.positive (t : ℝ) (ht : 0 < t) : 0 < p ν Y t := by
  rw [p,h.model t ht]
  exact mul_pos (Real.exp_pos _) (pow_pos (mul_pos h.scale (T_pos s ht)) _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Match.ratio {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    p μ X y * p ν Y x ≤ p μ X x * p ν Y y := by
  have hy := hx.trans hxy
  have h0 : F y * (c*T s x) ≤ F x * (c*T s y) := by
    linarith only [mul_le_mul_of_nonneg_left (h.arc.ratio x y hx hxy) h.scale.le]
  have he := pow_le_pow_left₀ (mul_nonneg (h.arc.pos _ hy).le
    (mul_pos h.scale (T_pos s hx)).le) h0 n
  rw [mul_pow (F y),mul_pow (F x)] at he
  simp only [p,h.orig x hx,h.orig y hy,h.model x hx,h.model y hy]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos (Real.exp_pos (-x)) (Real.exp_pos (-y))).le]

theorem Match.second (hj : Integrable Y ν) (hj2 : Integrable (fun y => Y y ^ 2) ν) :
    Integrable (fun x => X x ^ 2) μ := by
  apply unlift_second h.xm
  have he := h.positive 1 zero_lt_one
  let K := p μ X 1 / p ν Y 1
  have hk : 0 ≤ K := div_nonneg (p_nonneg _ _ _) he.le
  have hm : Measurable (fun t => p μ X t * t^2) :=
    (p_meas μ h.xm).mul (by fun_prop)
  refine ((p_int μ h.xm).add ((p_second h.ym hj hj2).const_mul K)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (p_nonneg _ _ _) (sq_nonneg _))]
  change _ ≤ p μ X t + K * (p ν Y t * t^2)
  rcases le_or_gt t 1 with ht|ht
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hk (mul_nonneg (p_nonneg _ _ _) (sq_nonneg _)))
    rcases lt_or_ge t 0 with ht'|ht'
    · rw [p_zero h.xn ht',zero_mul]
    · exact mul_le_of_le_one_right (p_nonneg _ _ _) (by nlinarith)
  · apply le_add_of_nonneg_of_le (p_nonneg _ _ _)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show K = p μ X 1 / p ν Y 1 from rfl,div_mul_eq_mul_div,le_div_iff₀ he]
    exact h.ratio zero_lt_one ht

theorem Match.mean (hi : Integrable X μ) (hj : Integrable Y ν) :
    (∫ x,X x ∂μ) ≤ ∫ y,Y y ∂ν := by
  have he := mean_le_of_ratio (p_int μ h.xm) (p_int ν h.ym)
    (p_mom h.xm hi) (p_mom h.ym hj)
    ((p_mass μ h.xm).trans (p_mass ν h.ym).symm)
    (fun _ ht => (p_zero h.xn ht).trans (p_zero h.yn ht).symm)
    (fun x y hx hxy hx' => by
      apply (mul_le_mul_iff_of_pos_right (h.positive x hx)).mp
      exact (h.ratio hx hxy).trans (by
        rw [mul_comm (p ν Y y)]
        exact mul_le_mul_of_nonneg_right hx'.le (p_nonneg _ _ _)))
  rw [p_mean h.xm hi,p_mean h.ym hj] at he
  exact le_of_add_le_add_right he

end Planar.CX
