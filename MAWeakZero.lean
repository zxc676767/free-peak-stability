import MAWeak
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {H α : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure α} {R M : ℝ}

theorem bounded_test {v : ℕ → Lp H 2 μ}
    (hi : ∀ j, Integrable (fun x => ‖v j x‖) μ)
    (ht : Tendsto (fun j => ∫ x, ‖v j x‖ ∂μ) atTop (𝓝 0))
    {z : Lp H 2 μ} (hz : ∀ᵐ x ∂μ, ‖z x‖ ≤ M) :
    Tendsto (fun j => ⟪v j,z⟫) atTop (𝓝 0) := by
  have hd (j) : |⟪v j,z⟫| ≤ M * ∫ x, ‖v j x‖ ∂μ := by
    rw [L2.inner_def,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (L2.integrable_inner (𝕜:=ℝ) (v j) z).abs ((hi j).const_mul M) ?_)
    filter_upwards [hz] with x hx
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) hd (by
    simpa only [mul_zero] using ht.const_mul M)

/-- Uniform boundedness in L² and vanishing L¹ imply weak L² convergence
to zero on the full ambient space, even for moving supports. -/
theorem weak_zero {v : ℕ → Lp H 2 μ} (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R)
    (hi : ∀ j, Integrable (fun x => ‖v j x‖) μ)
    (ht : Tendsto (fun j => ∫ x, ‖v j x‖ ∂μ) atTop (𝓝 0))
    (u : Lp H 2 μ) :
    Tendsto (fun j => ⟪v j,u⟫) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨z,hz⟩ := (Lp.simpleFunc.denseRange (μ:=μ) (E:=H) (by norm_num : (2:ℝ≥0∞) ≠ ∞))
    |>.exists_dist_lt u (by positivity : 0<(ε/2)/(R+1))
  have hz' : R * ‖u - (z : Lp H 2 μ)‖ < ε/2 := by
    rw [← dist_eq_norm]
    linarith only [(lt_div_iff₀ (by positivity : 0<R+1)).mp hz,
      dist_nonneg (x:=u) (y:=(z : Lp H 2 μ))]
  obtain ⟨B,hB⟩ := ((Lp.simpleFunc.toSimpleFunc z).finite_range.image norm).bddAbove
  have hb : ∀ᵐ x ∂μ, ‖(z : Lp H 2 μ) x‖ ≤ B := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun z] with x hx
    rw [← hx]
    exact hB (mem_image_of_mem _ (mem_range_self x))
  filter_upwards [Metric.tendsto_nhds.mp (bounded_test hi ht hb) _ (half_pos he)] with j hj
  refine (dist_triangle _ ⟪v j,(z : Lp H 2 μ)⟫ _).trans_lt ?_
  have h₁ : dist ⟪v j,u⟫ ⟪v j,(z : Lp H 2 μ)⟫ < ε/2 := by
    rw [Real.dist_eq,← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)).trans_lt hz')
  linarith only [h₁,hj]

end Planar.LV

