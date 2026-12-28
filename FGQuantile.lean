import FGUnique

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {A B : Set Ω} {q : ℝ}

/-- A no-ties quantile event uniquely optimizes the ordinary probability
minus the size-biased mass times the reciprocal threshold. -/
theorem quantile_gain (hZ : Integrable Z μ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂μ, (ω ∈ B → Z ω < q) ∧ (ω ∉ B → q < Z ω))
    (hne : (∫ ω in A, Z ω ∂μ) ≠ ∫ ω in B, Z ω ∂μ) :
    q * μ.real A - (∫ ω in A, Z ω ∂μ) < q * μ.real B - ∫ ω in B, Z ω ∂μ := by
  let g := fun ω => q-Z ω
  have hi : Integrable g μ := (integrable_const _).sub hZ
  have he (C : Set Ω) (hc : MeasurableSet C) :
      (∫ ω, C.indicator g ω ∂μ) = q*μ.real C - ∫ ω in C, Z ω ∂μ := by
    unfold g
    rw [integral_indicator hc,integral_sub (integrable_const _) hZ.integrableOn,
      setIntegral_const,smul_eq_mul,mul_comm]
  have hh : ∀ᵐ ω ∂μ, 0 ≤ B.indicator g ω - A.indicator g ω ∧
      (B.indicator g ω - A.indicator g ω = 0 → A.indicator Z ω = B.indicator Z ω) := by
    filter_upwards [h] with ω hω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B
    · simp [ha,hb]
    · have hn := hω.2 hb
      simp [ha,hb,g,hn.le,(sub_pos.mpr hn).ne']
    · have hn := hω.1 hb
      simp [ha,hb,g,hn.le,(sub_pos.mpr hn).ne']
    simp [ha,hb]
  have h₁ := (hi.indicator hB).sub (hi.indicator hA)
  have h₂ : ∀ᵐ ω ∂μ, 0 ≤ (B.indicator g - A.indicator g) ω := hh.mono fun _ h' => h'.1
  have h₃ : 0 < ∫ ω, (B.indicator g - A.indicator g) ω ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae h₂) ?_
    intro hz
    have hy := (integral_eq_zero_iff_of_nonneg_ae h₂ h₁).mp hz.symm
    apply hne
    rw [← integral_indicator hA,← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hh,hy] with ω hω he'
    exact hω.2 he'
  simp only [Pi.sub_apply] at h₃
  rw [integral_sub (hi.indicator hB) (hi.indicator hA),he B hB,he A hA] at h₃
  exact sub_pos.mp h₃

end Planar.FG

