import FGQuantileMax

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Ω → ℝ} {A B : Set Ω} {q : ℝ}

/-- The lower tails of the size-biased law cover every interior quantile
continuously whenever the law has no atoms. -/
theorem quantile_exists (hZ : Integrable Z μ) (hZm : Measurable Z)
    (h₀ : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (h₁ : (∫ ω, Z ω ∂μ) = 1)
    (ha : ∀ t : ℝ, ∀ᵐ ω ∂μ, Z ω ≠ t) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ q : ℝ, 0 < q ∧ (∫ ω in {ω | Z ω < q}, Z ω ∂μ) = x := by
  let A := fun q : ℝ => {ω | Z ω < q}
  let H := fun q => ∫ ω, (A q).indicator Z ω ∂μ
  have hm (q) : MeasurableSet (A q) := measurableSet_lt hZm measurable_const
  have hi (q) := (hZ.indicator (hm q)).aestronglyMeasurable
  have hb (q) : ∀ᵐ ω ∂μ, ‖(A q).indicator Z ω‖ ≤ ‖Z ω‖ := by
    filter_upwards with ω
    by_cases h : ω ∈ A q <;> simp [h]
  have hc : Continuous H := by
    refine continuous_iff_continuousAt.mpr ?_
    intro t
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖Z ω‖)
      (Eventually.of_forall hi) (Eventually.of_forall hb) hZ.norm ?_
    filter_upwards [ha t] with ω hω
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hω with h|h
    · filter_upwards [eventually_gt_nhds h] with q hq
      simp only [A,indicator_of_mem (show ω ∈ {ω | Z ω < q} from hq),
        indicator_of_mem (show ω ∈ {ω | Z ω < t} from h)]
    filter_upwards [eventually_lt_nhds h] with q hq
    simp only [A,indicator_of_not_mem (show ω ∉ {ω | Z ω < q} from not_lt.mpr hq.le),
      indicator_of_not_mem (show ω ∉ {ω | Z ω < t} from not_lt.mpr h.le)]
  have ht : Tendsto H atTop (𝓝 1) := by
    rw [← h₁]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖Z ω‖)
      (Eventually.of_forall hi) (Eventually.of_forall hb) hZ.norm ?_
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (Z ω)] with q hq
    exact (indicator_of_mem (show ω ∈ A q from hq) Z).symm
  have hz : H 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with ω hω
    exact indicator_of_not_mem (show ω ∉ A 0 from not_lt.mpr hω) Z
  obtain ⟨b,hb',hb''⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (eventually_gt_nhds hx.2))).exists
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hb'.le hc.continuousOn
    (show x ∈ Icc (H 0) (H b) from ⟨hz.trans_le hx.1.le,hb''.le⟩)
  refine ⟨q,lt_of_le_of_ne hq.1 ?_,?_⟩
  · rintro rfl
    exact hx.1.ne (hz.symm.trans hq')
  rw [← integral_indicator (hm q)]
  exact hq'

end Planar.FG

