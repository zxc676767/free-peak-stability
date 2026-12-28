import JDDifferentiate

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JD
open QP
variable {n : ℕ} {ν : Measure (Vec n)}


/-- Simultaneously choose a positive density point and a regular midpoint with a fixed x. -/
theorem midpoint [IsProbabilityMeasure ν] {f : Vec n → ℝ} (x : Vec n)
    (hmeas : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (he : ν = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ht : ∀ᵐ x ∂volume, Tendsto (avg ν x) (𝓝[>] 0) (𝓝 (f x))) :
    ∃ y, 0 < f y ∧ Tendsto (avg ν y) (𝓝[>] 0) (𝓝 (f y)) ∧
      Tendsto (avg ν ((1/2:ℝ) • x + (1/2:ℝ) • y)) (𝓝[>] 0)
        (𝓝 (f ((1/2:ℝ) • x + (1/2:ℝ) • y))) := by
  have hp : ∀ᵐ y ∂ν, 0 < f y := by
    rw [he,ae_withDensity_iff hmeas.ennreal_ofReal]
    filter_upwards with y hy
    refine (hnn y).lt_of_ne ?_
    intro h
    exact hy (by rw [← h,ENNReal.ofReal_zero])
  have hac : ν ≪ volume := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have h₁ : MeasurePreserving (fun y => (1/2:ℝ) • x + y) volume volume :=
    ⟨by fun_prop,map_add_left_eq_self _ _⟩
  have h₂ := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec n))
    (by norm_num : (1/2:ℝ) ≠ 0)
  exact (hp.and ((ht.and ((h₁.quasiMeasurePreserving.comp h₂).ae ht)).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr hac))).exists

end Planar.JD
