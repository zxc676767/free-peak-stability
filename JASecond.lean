import JASmooth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem small {P : ℕ → Measure ℝ} {A L : ℕ → ℝ} {u : ℝ}
    (hp : ∀ j, IsProbabilityMeasure (P j))
    (hi : ∀ j, Integrable (fun t : ℝ => t^2) (P j))
    (h0 : Tendsto (fun j => (∫ t, t^2 ∂P j)/(L j)^2) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun j => Real.sqrt (A j)/L j) atTop (𝓝 u)) :
    Tendsto (fun j => (∫ x, |x| ∂P j)/Real.sqrt (A j)) atTop (𝓝 0) := by
  have hh : Tendsto (fun j => (∫ x, |x| ∂P j)/L j) atTop (𝓝 0) := by
    have hs := h0.sqrt
    rw [Real.sqrt_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with j hj
      exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hj.le
    filter_upwards with j
    letI := hp j
    have hb := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (QE.first_bound (hi j))
      (sq_nonneg (L j)))
    rw [← div_pow,Real.sqrt_sq_eq_abs] at hb
    exact (le_abs_self _).trans hb
  have hd := hh.div hr hu.ne'
  rw [zero_div] at hd
  apply hd.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with j hj
  exact div_div_div_cancel_right₀ hj.ne' _ _

end Planar.JA
