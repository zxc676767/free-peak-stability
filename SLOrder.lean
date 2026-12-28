import SLIntegration

/-! Stop-loss characterization and strict comparison in the forward direction.
No boundedness, support restrictions, or densities are required. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.SL

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {φ : ℝ → ℝ}


theorem expectation_le (hx : Integrable X μ) (hy : Integrable Y ν)
    (he : (∫ x, X x ∂μ) = ∫ y, Y y ∂ν)
    (hc : ∀ u : ℝ, (∫ x, max (X x - u) 0 ∂μ) ≤ ∫ y, max (Y y - u) 0 ∂ν) :
    expectation μ X ≤ expectation ν Y := by
  intro u
  rw [expectation_eq hx, expectation_eq hy, he]
  exact add_le_add_right (hc _) _

theorem convexOrder (hx : Integrable X μ) (hy : Integrable Y ν)
    (he : (∫ x, X x ∂μ) = ∫ y, Y y ∂ν)
    (hc : ∀ u : ℝ, (∫ x, max (X x - u) 0 ∂μ) ≤ ∫ y, max (Y y - u) 0 ∂ν) :
    Center.ConvexOrder μ X ν Y := by
  intro φ hφ hi hj
  obtain ⟨hx', bx⟩ := expectation_formula hx hφ hi
  obtain ⟨hy', by'⟩ := expectation_formula hy hφ hj
  have h := integral_mono hx' hy' (expectation_le hx hy he hc)
  rw [bx,by',he] at h
  linarith only [h]

theorem strict (hx : Integrable X μ) (hy : Integrable Y ν)
    (he : (∫ x, X x ∂μ) = ∫ y, Y y ∂ν)
    (hc : ∀ u : ℝ, (∫ x, max (X x - u) 0 ∂μ) ≤ ∫ y, max (Y y - u) 0 ∂ν)
    (hs : ∃ u : ℝ, (∫ x, max (X x - u) 0 ∂μ) < ∫ y, max (Y y - u) 0 ∂ν)
    (hφ : StrictConvexOn ℝ univ φ)
    (hi : Integrable (φ ∘ X) μ) (hj : Integrable (φ ∘ Y) ν) :
    (∫ x, φ (X x) ∂μ) < ∫ y, φ (Y y) ∂ν := by
  obtain ⟨hx', bx⟩ := expectation_formula hx hφ.convexOn hi
  obtain ⟨hy', by'⟩ := expectation_formula hy hφ.convexOn hj
  let G := gradient hφ.convexOn
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv,huv⟩ := strict_interval hx hy hu
  have hpos : 0 < G.measure (Ioc u v) := by
    rw [StieltjesFunction.measure_Ioc,ENNReal.ofReal_pos]
    exact sub_pos.mpr (gradient_strict hφ hv)
  have h₂ : 0 < ∫ t, expectation ν Y t - expectation μ X t ∂G.measure := by
    apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t =>
      sub_nonneg.mpr (expectation_le hx hy he hc t)) (hy'.sub hx')).mpr
    refine hpos.trans_le (measure_mono ?_)
    intro t ht
    apply ne_of_gt
    change 0 < expectation ν Y t - expectation μ X t
    rw [sub_pos,expectation_eq hx,expectation_eq hy,he]
    exact add_lt_add_right (huv t ht) _
  rw [integral_sub hy' hx',bx,by',he] at h₂
  linarith only [h₂]

end Planar.SL

