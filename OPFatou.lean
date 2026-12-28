import OPMin
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.OP

theorem integrable_lower {U : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {b : ℝ}
    (hU : MeasurableSet U) (hG : Measurable G)
    (hp : ∀ y∈U, 0≤G y)
    (hF : ∀ᶠ j in atTop, IntegrableOn (F j) U ∧ (∀ y∈U, 0≤F j y) ∧ (∫ y in U, F j y)≤b)
    (he : ∀ y∈U, ∀ a<G y, ∀ᶠ j in atTop, a<F j y) :
    IntegrableOn G U := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  let μ := volume.restrict U
  let H := fun j y => ENNReal.ofReal (2*F (j+N) y)
  have hi (j) := hN (j+N) (Nat.le_add_left N j)
  have hm (j) : AEMeasurable (H j) μ :=
    (((hi j).1.const_mul (2:ℝ)).aemeasurable).ennreal_ofReal
  have hh : (∫⁻ y, ‖G y‖ₑ ∂μ) ≤ ∫⁻ y, liminf (fun j => H j y) atTop ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU] with y hy
    refine le_liminf_of_le (by isBoundedDefault) ?_
    rcases (hp y hy).eq_or_lt with h|h
    · simp [←h]
    filter_upwards [(tendsto_add_atTop_nat N).eventually (he y hy _ (half_lt_self h))]
      with j hj
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos h]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hj])
  have hb : liminf (fun j => ∫⁻ y, H j y ∂μ) atTop ≤ ENNReal.ofReal (2*b) := by
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro a ha
    obtain ⟨j,hj⟩ := ha.exists
    refine hj.trans ?_
    unfold H
    have hu : ∀ᵐ y ∂μ, 0≤2*F (j+N) y := by
      filter_upwards [ae_restrict_mem hU] with y hy
      exact mul_nonneg (by norm_num) ((hi j).2.1 y hy)
    rw [←ofReal_integral_eq_lintegral_ofReal ((hi j).1.const_mul 2) hu,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hi j).2.2 (by norm_num))
  exact ⟨hG.aestronglyMeasurable,
    (hh.trans ((lintegral_liminf_le' hm).trans hb)).trans_lt ENNReal.ofReal_lt_top⟩

end Planar.OP
