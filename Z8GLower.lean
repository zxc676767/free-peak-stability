import Z8GWindow
import Z8GSquare

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)


/-- A lower estimate valid at every nonnegative cutoff, including zero. -/
theorem weighted_lower (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ)
    (hq : 0 < q) (hr : 0 < r)
    (he : ∀ z : ℝ, 0 ≤ z → tail μ U z ≤ q*Real.exp (-r*z/q)) (hc : 0 ≤ c) :
    2*((r*mass μ U/q^2-1)*c+1-Real.exp (-c)) ≤ r^2 * square μ U / q^3 := by
  let T := c*q/r
  have ht : 0 ≤ T := by unfold T;positivity
  let f := fun t => mass μ U - q^2/r*(1-Real.exp (-r*t/q))
  let F := fun t => (mass μ U-q^2/r)*t - q^3/r^2*Real.exp (-r*t/q)
  have hcont : Continuous f := by unfold f;fun_prop
  have hd (z : ℝ) : HasDerivAt F (f z) z := by
    have h := hasDerivAt_id' z
    convert (h.const_mul (mass μ U-q^2/r)).sub
      ((((h.const_mul (-r)).div_const q).exp).const_mul (q^3/r^2)) using 1
    unfold f
    field_simp
    ring
  have h₁ : (∫ t in Ioc 0 T, f t) = F T - F 0 := by
    rw [←intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        (hcont.intervalIntegrable _ _)]
  have h₂ : (∫ t in Ioc 0 T, f t) ≤ ∫ t in I, excess μ U t := by
    have hh := (excess_square hi hj).1
    have hn : 0 ≤ᵐ[volume.restrict I] excess μ U :=
      Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _
    refine le_trans ?_ (setIntegral_mono_set hh hn
      (Eventually.of_forall (Ioc_subset_Ioi_self (a:=(0:ℝ)) (b:=T))))
    exact setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hh.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      (fun z hz => excess_lower hi hq hr he hz.1.le)
  rw [h₁,(excess_square hi hj).2] at h₂
  calc
    _ = 2*r^2/q^3 * (F T-F 0) := by
      dsimp only [F]
      rw [show -r*T/q = -c by unfold T;field_simp;ring,mul_zero,mul_zero,
        zero_div,Real.exp_zero]
      unfold T
      field_simp
      ring
    _ ≤ 2*r^2/q^3 * (square μ U/2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

/-- Cubic refinement of the Cauchy lower bound, with no atomlessness assumption. -/
theorem square_lower (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ)
    (hq : 0 < q) (hr : 0 < r)
    (he : ∀ z : ℝ, 0 ≤ z → tail μ U z ≤ q*Real.exp (-r*z/q)) :
    (r*mass μ U)^2 * (1+(r*mass μ U/q^2)/3) / q ≤ r^2 * square μ U := by
  have h := Z8D.second_lower (u:=r*mass μ U/q^2)
    (div_nonneg (mul_nonneg hr.le (mass_nonneg _ _)) (sq_nonneg _))
    (fun _ hc => weighted_lower hi hj hq hr he hc)
  calc
    _ = q^3 * ((r*mass μ U/q^2)^2 * (1+(r*mass μ U/q^2)/3)) := by
      field_simp
      ring
    _ ≤ q^3 * (r^2 * square μ U / q^3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end Planar.Z8G
