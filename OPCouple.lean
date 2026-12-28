import OPLimit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure (Space n)}
  {X Y : Ω → Space n} {P : Space n → Dual n} {N k : ℕ}


theorem Plan.apply_first (h : Plan μ ν X Y) {E : Space n → Prop}
    (he : ∀ᵐ x ∂ν, E x) : ∀ᵐ ω ∂μ, E (X ω) :=
  ae_of_ae_map h.first.1.aemeasurable (ae_mono h.first.2 he)

theorem Plan.apply_last (h : Plan μ ν X Y) {E : Space n → Prop}
    (he : ∀ᵐ x ∂ν, E x) : ∀ᵐ ω ∂μ, E (Y ω) :=
  ae_of_ae_map h.last.1.aemeasurable (ae_mono h.last.2 he)

variable {P : ℕ → Space n → Dual n} {R M : ℝ}

theorem Plan.normal_limit [IsFiniteMeasure μ] (h : Plan μ ν X Y)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R)
    (hp : ∀ j, AEMeasurable (P j) ν)
    (hM : ∀ j, ∀ᵐ x ∂ν, ‖P j x‖≤M)
    (he : ∀ᵐ ω ∂μ, Tendsto (fun j => P j (Y ω) - P j (X ω)) atTop (𝓝 0)) :
    (∀ j, Integrable (angular (P j) X Y) μ) ∧
    Tendsto (fun j => ∫ ω, angular (P j) X Y ω ∂μ) atTop (𝓝 0) := by
  have ha (j) : AEStronglyMeasurable (angular (P j) X Y) μ := by
    have hx := ((hp j).mono_measure h.first.2).comp_measurable h.first.1
    have hy := ((hp j).mono_measure h.last.2).comp_measurable h.last.1
    exact ((show Continuous (fun p : Dual n × Space n => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp_aemeasurable
      ((hy.sub hx).prodMk (h.last.1.sub h.first.1).aemeasurable)).aestronglyMeasurable
  have hb (j) : ∀ᵐ ω ∂μ, ‖angular (P j) X Y ω‖ ≤ (M+M)*(R+R) := by
    filter_upwards [h.apply_first hR,h.apply_last hR,h.apply_first (hM j),h.apply_last (hM j)]
      with ω hx hy hx' hy'
    have he' := (norm_sub_le (P j (Y ω)) (P j (X ω))).trans (add_le_add hy' hx')
    exact ((P j (Y ω)-P j (X ω)).le_opNorm _).trans (mul_le_mul he'
      ((norm_sub_le _ _).trans (add_le_add hy hx)) (norm_nonneg _)
      ((norm_nonneg _).trans he'))
  refine ⟨fun j => (integrable_const _).mono' (ha j) (hb j),?_⟩
  rw [← integral_zero Ω ℝ (μ:=μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (M+M)*(R+R))
    ha (integrable_const _) hb ?_
  filter_upwards [he] with ω hω
  have hl := ((ContinuousLinearMap.apply ℝ ℝ (Y ω-X ω)).continuous.tendsto _).comp hω
  simpa only [map_zero] using hl

end Planar.OP
