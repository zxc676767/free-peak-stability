import FGQuantileExist

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Ω → ℝ} {A B : Set Ω} {q : ℝ}

/-- No regularity of the density or of its inverse distribution is needed. -/
theorem data_exists (hZ : Integrable Z μ) (hZm : Measurable Z)
    (h₀ : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (h₁ : (∫ ω, Z ω ∂μ) = 1)
    (ha : ∀ t : ℝ, ∀ᵐ ω ∂μ, Z ω ≠ t) :
    ∃ E F, QuantileData μ Z E F ∧ E (-1) = ∅ := by
  have ht (c : ℝ) : ∃ q : ℝ, c ∈ Ioo (-1:ℝ) 1 →
      0 < q ∧ (∫ ω in {ω | Z ω < q}, Z ω ∂μ) = (1+c)/2 := by
    by_cases hc : c ∈ Ioo (-1:ℝ) 1
    · obtain ⟨q,hq⟩ := quantile_exists hZ hZm h₀ h₁ ha (x:=(1+c)/2)
        ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun h => (hc h).elim⟩
  choose q hq using ht
  let E := fun c : ℝ => if c = -1 then (∅ : Set Ω) else
    if c = 1 then univ else {ω | Z ω < q c}
  have he (c : ℝ) (hc : c ∈ Ioo (-1:ℝ) 1) : E c = {ω | Z ω < q c} := by
    simp [E,hc.1.ne',hc.2.ne]
  refine ⟨E,(fun c => 2*μ.real (E c)-1-c),⟨hZ,?_,?_,fun _ _ => rfl,?_,?_⟩,by simp [E]⟩
  · intro c hc
    unfold E
    split_ifs <;> first | exact MeasurableSet.empty | exact MeasurableSet.univ |
      exact measurableSet_lt hZm measurable_const
  · intro c hc
    rcases hc.1.eq_or_lt with h|h
    · subst c
      norm_num [E]
    rcases hc.2.eq_or_lt with h'|h'
    · subst c
      norm_num [E,h₁]
    rw [he c ⟨h,h'⟩]
    exact (hq c ⟨h,h'⟩).2
  · norm_num [E]
  intro c hc
  refine ⟨q c,(hq c hc).1,?_⟩
  rw [he c hc]
  filter_upwards [ha (q c)] with ω hω
  exact ⟨fun h => h,fun h => lt_of_le_of_ne (not_lt.mp h) hω.symm⟩


variable [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : Ω' → ℝ}

theorem unique_for_laws (hZ : Integrable Z μ) (hZm : Measurable Z)
    (hz₀ : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hz₁ : (∫ ω, Z ω ∂μ) = 1)
    (hza : ∀ t : ℝ, ∀ᵐ ω ∂μ, Z ω ≠ t)
    (hW : Integrable W ν) (hWm : Measurable W)
    (hw₀ : ∀ᵐ ω ∂ν, 0 ≤ W ω) (hw₁ : (∫ ω, W ω ∂ν) = 1)
    (hwa : ∀ t : ℝ, ∀ᵐ ω ∂ν, W ω ≠ t) :
    ∃ E F H L, QuantileData μ Z E F ∧ QuantileData ν W H L ∧
      E (-1) = ∅ ∧ H (-1) = ∅ ∧
      ∃! c : ℝ, c ∈ Ioo (-1:ℝ) 1 ∧ 0 < objective F L c ∧
        IsMaxOn (objective F L) (Icc (-1:ℝ) 1) c := by
  obtain ⟨E,F,hf,he⟩ := data_exists hZ hZm hz₀ hz₁ hza
  obtain ⟨H,L,hl,hh⟩ := data_exists hW hWm hw₀ hw₁ hwa
  exact ⟨E,F,H,L,hf,hl,he,hh,quantile_maximizer hf hl⟩

end Planar.FG

