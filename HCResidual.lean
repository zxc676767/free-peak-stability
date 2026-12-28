import HCRoot

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R α B G : Ω → ℝ}

/-- The cone probability is h dS/n, R the mixed area density.
The residual bound does not assume R close to a constant pointwise. -/
theorem residual_bound (hd : 1 ≤ d) (hα : Integrable α μ) (hR : Integrable R μ)
    (hc : ∫ y, α y ∂μ = 0) (hn : ∀ᵐ y ∂μ, 0 < R y)
    (hdet : ∀ᵐ y ∂μ, 1+t*α y ≤ R y ^ d)
    (ht : ∀ᵐ y ∂μ, |α y| ≤ T) (hs : |t| * T ≤ 1/2)
    (hm : |(∫ y, R y ∂μ)-1| ≤ 6*T^2*t^2) :
    (∫ y, |R y-1-(t/d)*α y| ∂μ) ≤ 10*T^2*t^2 := by
  let W := fun y => R y - 1 - (t/(d:ℝ))*α y
  have hi : Integrable W μ := (hR.sub (integrable_const 1)).sub (hα.const_mul _)
  have hw : (∫ y, W y ∂μ) = (∫ y, R y ∂μ)-1 := by
    have hi' : Integrable (fun y => R y-1) μ := hR.sub (integrable_const 1)
    unfold W
    rw [integral_sub hi' (hα.const_mul _),
      integral_sub hR (integrable_const _),integral_const_mul,hc,integral_const,
      measureReal_univ_eq_one,one_smul,mul_zero,sub_zero]
  have hub : (∫ y, |W y| ∂μ) ≤ ∫ y, W y + 4*T^2*t^2 ∂μ := by
    refine integral_mono_ae hi.abs (hi.add (integrable_const _)) ?_
    filter_upwards [hn,hdet,ht] with y hy hd' ht'
    have hx : |t*α y| ≤ |t| * T := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
    have h₁ := root_lower hd (hx.trans hs) hy hd'
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,mul_pow,sq_abs] at h₂
    show |W y| ≤ W y + 4*T^2*t^2
    unfold W
    rw [div_mul_eq_mul_div]
    refine abs_le.mpr ⟨?_,le_add_of_nonneg_right (by positivity)⟩
    rw [mul_pow] at h₁
    linarith only [h₁,h₂]
  rw [integral_add hi (integrable_const _),hw,integral_const,measureReal_univ_eq_one,one_smul] at hub
  exact hub.trans (by linarith only [(abs_le.mp hm).2])

end Planar.HC

