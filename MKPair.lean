import MKBary

/-! A probability measure with two endpoint atoms and a weighted pushforward in between. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem pair_probability (hd : Dom I) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {ν : Measure ℝ} {w p : ℝ → ℝ} (hw : Measurable w) (hp : Measurable p)
    (hw₀ : ∀ u, 0 ≤ w u) (hp₀ : ∀ u, p u ∈ Icc 0 (lastPoint I))
    (hi : Integrable w ν) (he : α + β + (∫ u, w u ∂ν) = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) ∧
      ∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 (lastPoint I)) →
        (∫ x, q x ∂μ) = α * q 0 + β * q (lastPoint I) + ∫ u, w u * q (p u) ∂ν := by
  let μ₀ := ENNReal.ofReal α • Measure.dirac (0:ℝ)
  let μ₁ := ENNReal.ofReal β • Measure.dirac (lastPoint I)
  let μ₂ := (ν.withDensity (fun u => ENNReal.ofReal (w u))).map p
  let μ := μ₀ + μ₁ + μ₂
  have hP : IsProbabilityMeasure μ := by
    constructor
    have hi' : 0 ≤ ∫ u, w u ∂ν := integral_nonneg hw₀
    unfold μ μ₀ μ₁ μ₂
    rw [Measure.add_apply,Measure.add_apply,Measure.map_apply hp MeasurableSet.univ,
      preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hw₀),
      Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add ha hb,
      ← ENNReal.ofReal_add (add_nonneg ha hb) hi',he,ENNReal.ofReal_one]
  have hs : ∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I) := by
    unfold μ
    rw [ae_add_measure_iff,ae_add_measure_iff]
    refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,?_⟩
    · rw [ae_dirac_eq]
      exact (show (0:ℝ) ∈ Icc 0 (lastPoint I) from ⟨le_rfl,(last_pos hd).le⟩)
    · rw [ae_dirac_eq]
      exact (show lastPoint I ∈ Icc 0 (lastPoint I) from ⟨(last_pos hd).le,le_rfl⟩)
    · exact (ae_map_iff hp.aemeasurable measurableSet_Icc).mpr (Eventually.of_forall hp₀)
  refine ⟨μ,hP,hs,fun q hq => ?_⟩
  letI := hP
  have hI := compact_int hs hq
  obtain ⟨h₀₁,h₂⟩ := integrable_add_measure.mp hI
  obtain ⟨h₀,h₁⟩ := integrable_add_measure.mp h₀₁
  unfold μ
  rw [integral_add_measure h₀₁ h₂,integral_add_measure h₀ h₁]
  unfold μ₀ μ₁ μ₂
  rw [integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul,
    integral_map hp.aemeasurable h₂.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (hw₀ u),smul_eq_mul]

end Planar.MT

