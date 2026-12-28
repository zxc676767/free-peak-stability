import NPResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

theorem ae_extract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ j x, 0 ≤ f j x)
    (hi : ∀ᶠ j in atTop, Integrable (f j) μ)
    (ht : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ x ∂μ, Tendsto (fun j => f (p j) x) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  let g := fun j => f (j+N)
  have hg (j) : Integrable (g j) μ := hN _ (Nat.le_add_left _ _)
  have he : TendstoInMeasure μ g atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1:ℝ≥0∞)≠0)
      (fun i => (hg i).aestronglyMeasurable) aestronglyMeasurable_zero
    have hl := ENNReal.tendsto_ofReal (ht.comp (tendsto_add_atTop_nat N))
    rw [ENNReal.ofReal_zero] at hl
    refine hl.congr' (Eventually.of_forall (fun j => ?_))
    change ENNReal.ofReal (∫ x, g j x ∂μ) = eLpNorm (g j - 0) 1 μ
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,ofReal_integral_eq_lintegral_ofReal
      (hg j) (Eventually.of_forall (hf _))]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (show 0≤g j x from hf _ _)]
  obtain ⟨p,hp,h⟩ := he.exists_seq_tendsto_ae
  exact ⟨fun j => p j+N,fun _ _ h => Nat.add_lt_add_right (hp h) _,h⟩

end Planar.OA
