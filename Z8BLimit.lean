import Z8BShape
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open Dimension ND CX BP


theorem ratio_limit (a y : ℝ) :
    Tendsto (fun n : ℕ => ratio n a y) atTop (𝓝 (Real.exp (a*(y-1)))) := by
  rw [mul_sub,mul_one,Real.exp_sub]
  exact (tendsto_one_plus_div_pow_exp (a*y)).div (tendsto_one_plus_div_pow_exp a)
    (Real.exp_pos _).ne'

theorem realize_limit {a : ℝ} (ha : 0 < a) :
    ∃ f : ∀ n, Space n → ℝ, (∀ n : ℕ, 0 < n → Law 0 (f n)) ∧
      (∀ y ∈ Ioc (0:ℝ) 1, Tendsto
        (fun n : ℕ => (sampling (f n)).real {x | (n:ℝ)*information (f n) x ≤ y})
        atTop (𝓝 (Real.exp (a*(y-1))))) ∧
      (∀ n : ℕ, 0 < n → ∀ᵐ x ∂sampling (f n),
        (n:ℝ)*information (f n) x ∈ Icc (0:ℝ) 1) := by
  let f : ∀ n, Space n → ℝ := fun n =>
    if h : 0 < n then (actual h ha).choose else 0
  have he (n : ℕ) (hn : 0 < n) : f n = (actual hn ha).choose := dif_pos hn
  refine ⟨f,fun n hn => by rw [he n hn]; exact (actual hn ha).choose_spec.1,?_,
    fun n hn => by rw [he n hn]; exact (actual hn ha).choose_spec.2.1⟩
  intro y hy
  have h := ratio_limit a y
  have h' : Tendsto (fun n : ℕ => Real.exp (1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1).rexp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => ratio n a y / Real.exp (1/(n:ℝ))) atTop _
      from by simpa only [div_one] using h.div h' one_ne_zero)
    (show Tendsto (fun n : ℕ => ratio n a y * Real.exp (1/(n:ℝ))) atTop _
      from by simpa only [mul_one] using h.mul h')
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [he n hn]
    exact ((actual hn ha).choose_spec.2.2 y hy).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [he n hn]
    exact ((actual hn ha).choose_spec.2.2 y hy).2

end Planar.Z8B
