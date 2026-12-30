import Z8GSquare

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)


theorem square_upper (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ)
    (hp : 0 < p)
    (hc : ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → p * tail μ U (z+w) ≤ tail μ U z * tail μ U w) :
    square μ U ≤ 2 * (mass μ U)^2 / p := by
  have hs (z : ℝ) (hz : 0 ≤ z) : p * excess μ U z ≤ tail μ U z * mass μ U := by
    have h := integral_mono_ae ((integral_tail hi z).1.integrable.const_mul p)
      ((mass_layer hi).1.integrable.const_mul (tail μ U z)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        exact hc z w hz hw.le)
    rwa [integral_const_mul,integral_const_mul,(integral_tail hi z).2,(mass_layer hi).2] at h
  have h := integral_mono_ae ((excess_square hi hj).1.integrable.const_mul p)
    ((mass_layer hi).1.integrable.mul_const (mass μ U)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact hs z hz.le)
  rw [integral_const_mul,integral_mul_const,(excess_square hi hj).2,(mass_layer hi).2] at h
  rw [le_div_iff₀ hp]
  linarith only [h]

end Planar.Z8G
