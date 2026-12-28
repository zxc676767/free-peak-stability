import OPTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.OP

/-- Integrated lower bound using only an eventual strict comparison
at each point. The scale and the strict threshold may depend on that point. -/
theorem integrate_lower {U : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {b : ℝ}
    (hU : MeasurableSet U) (hG : IntegrableOn G U)
    (hp : ∀ y∈U, 0≤G y)
    (hF : ∀ᶠ j in atTop, IntegrableOn (F j) U ∧ ∀ y∈U, 0≤F j y)
    (he : ∀ y∈U, ∀ a<G y, ∀ᶠ j in atTop, a<F j y)
    (hb : ∀ c>b, ∀ᶠ j in atTop, (∫ y in U, F j y)≤c) :
    (∫ y in U, G y)≤b := by
  let H := fun j y => min (F j y) (G y)
  have hH : ∀ᶠ j in atTop, IntegrableOn (H j) U :=
    hF.mono fun j hj => hj.1.inf hG
  have hh : Tendsto (fun j => ∫ y in U, H j y) atTop (𝓝 (∫ y in U, G y)) := by
    refine tendsto_integral_filter_of_dominated_convergence G (hH.mono fun _ hj => hj.1)
      ?_ hG ?_
    · filter_upwards [hF] with j hj
      filter_upwards [ae_restrict_mem hU] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hj.2 _ hy) (hp _ hy))]
      exact min_le_right _ _
    filter_upwards [ae_restrict_mem hU] with y hy
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
    · filter_upwards [he y hy a ha] with j hj
      exact lt_min hj ha
    exact Eventually.of_forall fun _ => (min_le_right _ _).trans_lt ha
  apply le_of_not_gt
  intro hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  obtain ⟨j,hi,hj,hu,hv⟩ := (hH.and (hF.and ((hb c hc).and
    (hh.eventually_const_lt hc')))).exists
  exact not_lt.mpr ((integral_mono hi hj.1 (fun _ => min_le_left _ _)).trans hu) hv

end Planar.OP
