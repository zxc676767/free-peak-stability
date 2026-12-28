import LDLinear
import HIHeight

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open Dimension ND Ref BP BL PR

/-- Dominated convergence with an exceptional error controlled only in L¹,
    as needed at heights entering or leaving the admissible range. -/
theorem dominated_extra {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f R : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hw : Integrable W μ)
    (hr : ∀ j, Integrable (R j) μ)
    (hs : Tendsto (fun j => ∫ y, R j y ∂μ) atTop (𝓝 0))
    (he : ∀ j, ∀ᵐ y ∂μ, |f j y| ≤ |W y| + R j y ∧ 0 ≤ R j y)
    (hp : ∀ᵐ y ∂μ, Tendsto (fun j => f j y) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 0) := by
  let g := fun j y => min |W y| |f j y|
  have hg (j : ℕ) : Integrable (g j) μ := hw.abs.inf (hf j).abs
  have ht : Tendsto (fun j => ∫ y, g j y ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ:=μ)]
    apply tendsto_integral_of_dominated_convergence (fun y => |W y|)
      (fun j => (hg j).aestronglyMeasurable) hw.abs
    · intro j
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g j y from
        le_min (abs_nonneg _) (abs_nonneg _))]
      exact min_le_left _ _
    filter_upwards [hp] with y hy
    simpa [g,min_eq_right (abs_nonneg (W y))] using
      (tendsto_const_nhds (x:=|W y|)).min hy.abs
  have hlim := ht.add hs
  rw [add_zero] at hlim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hlim
  rw [← integral_add (hg j) (hr j)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hf j).abs ((hg j).add (hr j)) ?_)
  filter_upwards [he j] with y hy
  change |f j y| ≤ min |W y| |f j y| + R j y
  rcases min_choice |W y| |f j y| with h|h
  · rw [h]; exact hy.1
  rw [h]; exact le_add_of_nonneg_right hy.2

end Planar.LD

