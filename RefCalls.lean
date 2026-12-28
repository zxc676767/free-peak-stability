import RefSquare
import CenterOrder

/-! A one-sided test extracts a quantitative variance gap directly
from convex order for a shifted nonnegative random variable. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref

def upper (d t : ℝ) := (max (t-d) 0)^2
def lower (d t : ℝ) := (max (d-t) 0)^2

theorem split_square (d t : ℝ) : upper d t + lower d t = (t-d)^2 := by
  unfold upper lower
  rcases le_total t d with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring

theorem upper_convex (d : ℝ) : ConvexOn ℝ univ (upper d) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul,upper]
  let u := max (x-d) 0
  let v := max (y-d) 0
  have h0 := add_nonneg (mul_nonneg ha (le_max_right (x-d) 0)) (mul_nonneg hb (le_max_right (y-d) 0))
  have h1 : max (a*x+b*y-d) 0 ≤ a*u+b*v := by
    refine max_le ?_ h0
    change _ ≤ a * max (x-d) 0 + b * max (y-d) 0
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (x-d) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (y-d) 0) hb,congrArg (fun t => t*d) hab]
  refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
  change (a*u+b*v)^2 ≤ a*u^2+b*v^2
  have hpos := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))
  linarith only [hpos,congrArg (fun t => t*(a*u^2+b*v^2)) hab]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem side_integrals (hy : Integrable Y ν) (h2 : Integrable (fun y => Y y ^ 2) ν)
    (d : ℝ) : Integrable (fun y => upper d (Y y)) ν ∧
    Integrable (fun y => lower d (Y y)) ν ∧
    (∫ y, upper d (Y y) ∂ν) + (∫ y, lower d (Y y) ∂ν) =
      (∫ y, Y y^2 ∂ν) - (2*d)*(∫ y, Y y ∂ν) + d^2 := by
  obtain ⟨hi,he⟩ := square_center hy h2 d
  have hu : Integrable (fun y => upper d (Y y)) ν := by
    have hc : Continuous (upper d) := by unfold upper; fun_prop
    apply hi.mono' (hc.comp_aestronglyMeasurable hy.aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ upper d (Y y) from sq_nonneg _), ← split_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl : Integrable (fun y => lower d (Y y)) ν := by
    have hc : Continuous (lower d) := by unfold lower; fun_prop
    apply hi.mono' (hc.comp_aestronglyMeasurable hy.aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ lower d (Y y) from sq_nonneg _), ← split_square]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨hu,hl,?_⟩
  rw [← integral_add hu hl,← he]
  simp_rw [split_square]

theorem shifted_gap (hx : Integrable X μ) (hy : Integrable Y ν)
    (h2x : Integrable (fun x => X x ^ 2) μ) (h2 : Integrable (fun y => Y y ^ 2) ν)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ X x) {d : ℝ}
    (he : (∫ x, X x ∂μ) + d = ∫ y, Y y ∂ν)
    (ho : Center.ConvexOrder μ (fun x => X x+d) ν Y) :
    (∫ y, lower d (Y y) ∂ν) ≤
      (∫ y, (Y y - ∫ z, Y z ∂ν)^2 ∂ν) - (∫ x, (X x - ∫ z, X z ∂μ)^2 ∂μ) := by
  have e : (fun x => upper d (X x+d)) =ᵐ[μ] fun x => X x ^ 2 := by
    filter_upwards [h0] with x hx
    simp [upper, max_eq_left hx]
  obtain ⟨hu,_,hs⟩ := side_integrals hy h2 d
  have hi := ho (upper d) (upper_convex d) (h2x.congr e.symm) hu
  rw [integral_congr_ae e] at hi
  rw [var_eq hy h2, var_eq hx h2x,← he]
  rw [← he] at hs
  linarith only [hs,hi]

end Planar.Ref
