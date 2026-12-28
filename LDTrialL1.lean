import LDEnvelope

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K : Profile μ} {G H : ℕ → Profile μ}
    {δ a : ℕ → ℝ} {b : ℕ → E} {A : ℝ}

/-- L¹ first variation for translations and changes of scale.
    Both the comparison body and its affine image may vary.
    No smoothness or regular-normal assumption on K. -/
theorem trial_L1 (hG : closeTo K G) (hH : closeTo K H)
    (hδ : ∀ j, 0<δ j) (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hh : ∀ᶠ j in atTop, 0 ≤ 1+δ j*a j ∧ Trial (G j) (H j) (δ j) (a j) (b j)) :
    Tendsto (fun j => ∫ ω, |trialError K (G j) (H j) (δ j) (a j) (b j) ω|
      ∂μ.toSphere) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := trial_envelope hG hH hδ hB hh
  have hβ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b) := ⟨A,hB.mono fun _ h => h.1⟩
  have hα : IsBoundedUnder (· ≤ ·) atTop (norm ∘ a) := by
    refine ⟨A,show ∀ᶠ j in atTop, ‖a j‖ ≤ A from ?_⟩
    simpa [Real.norm_eq_abs] using hB.mono (fun _ h => h.2)
  rw [← integral_zero (sphere (0:E) 1) ℝ (μ:=μ.toSphere)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun j => ?_) ?_ (integrable_const C) ?_
  · have ht : AEMeasurable (trialError K (G j) (H j) (δ j) (a j) (b j)) μ.toSphere :=
      (((rad_meas (H j)).sub (rad_meas (G j))).div_const _).sub
        ((rad_meas K).mul ((normal_meas K (b j)).add aemeasurable_const))
    exact (continuous_abs.measurable.comp_aemeasurable ht).aestronglyMeasurable
  · filter_upwards [hC] with j hj
    filter_upwards [hj] with ω hω
    simpa only [Real.norm_eq_abs,abs_abs] using hω
  filter_upwards [normal_ae K,close_radial hG,close_radial hH,
    ae_all_iff.mpr (fun j => (G j).ray),ae_all_iff.mpr (fun j => (H j).ray)]
      with ω hω hr hu hg hk
  simpa only [trialError,abs_zero] using
    (trial_pointwise hG hH hr hu hδ hβ hα hh hω.2 hg hk).abs

end Planar.LD

