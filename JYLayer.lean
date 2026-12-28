import JYMixBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

variable {μ : Measure ℝ} {g : ℝ → ℝ} {A : Set ℝ}

/-- Layer-cake decomposition with the normalizing probabilities retained in
the mixing measure. -/
theorem as_mixture [IsFiniteMeasure μ] (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (a : ℝ) (hA : MeasurableSet A) :
    (ENNReal.ofReal a • Measure.dirac 0 +
      μ.withDensity (fun t => ENNReal.ofReal (g t)) : Measure ℝ) A =
      ∫⁻ u, component μ g u A ∂mixing μ g a := by
  rw [Measure.add_apply,Measure.smul_apply,withDensity_apply _ hA,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hp) hg.aemeasurable,
    mixing,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,component_zero,
    lintegral_withDensity_eq_lintegral_mul _ (weight_meas μ g) (component_meas μ g hA)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (weight_component hg hu hA).symm

theorem normalization [IsFiniteMeasure μ] (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (ha : IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac 0 +
      μ.withDensity (fun t => ENNReal.ofReal (g t)))) :
    IsProbabilityMeasure (mixing μ g a) := by
  have h := as_mixture (μ:=μ) hg hp a MeasurableSet.univ
  have he (u) : component μ g u univ = 1 := (component_prob (μ:=μ) g u).measure_univ
  constructor
  simp only [ha.measure_univ,he,lintegral_const,Measure.restrict_univ,one_mul] at h
  exact h.symm

theorem U_prob (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : IsProbabilityMeasure (U_law n s) := by
  rw [← U_law_eq hn hs]
  exact isProbabilityMeasure_map ((T_continuous s).measurable.comp
    (Center.W_measurable n s)).aemeasurable

theorem U_noatom (n : ℕ) (s : ℝ) (a : ℝ) : ∀ᵐ t ∂U_law n s, t ≠ a := by
  have h : ae (U_law n s) ≤ ae (volume.restrict (BP.interval s)) :=
    Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
  exact (ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ a by simp [ae_iff])).filter_mono h

end Planar.JY
