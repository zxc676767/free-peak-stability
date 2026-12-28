import LYLimit
noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LY
open KY LD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "S" => sphere (0:E) 1
local notation "D" => E →L[ℝ] ℝ
variable {K : LD.Profile μ} {G H : ℕ → LD.Profile μ}
  {ω : sphere (0:E) 1} {z : E →L[ℝ] ℝ} {A : ℝ} {δ : ℕ → ℝ}
  {b : ℕ → (E →L[ℝ] ℝ) → E → ℝ}

variable {w : sphere (0:E) 1 → ℝ}

theorem variation (hG : closeTo K G) (hA : 0≤A)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j))
    (hw : TraceLimit K b w) :
    Tendsto (fun j => ∫ ω, |diff G H δ j ω - K.r ω*w ω| ∂μ.toSphere)
      atTop (𝓝 0) := by
  have hp := pointwise hG hd ht h hw
  have hm (j) : AEMeasurable (diff G H δ j) μ.toSphere :=
    ((rad_meas (H j)).sub (rad_meas (G j))).div_const _
  have hl : AEMeasurable (fun ω => K.r ω*w ω) μ.toSphere :=
    aemeasurable_of_tendsto_metrizable_ae atTop hm hp
  obtain ⟨M,hM,hb⟩ := profile_bound K
  have he : ∀ᶠ j in atTop, ∀ᵐ ω ∂μ.toSphere, |diff G H δ j ω| ≤ M*A := by
    filter_upwards [hb G hG] with j hj
    filter_upwards [hj,(G j).ray,(H j).ray] with ω hk hg hh
    exact (bounded (h j) (hd j) hg hh).trans (mul_le_mul_of_nonneg_right hk.1 hA)
  have hk : ∀ᵐ ω ∂μ.toSphere, |K.r ω*w ω| ≤ M*A := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    have hf : ∀ᵐ ω ∂μ.toSphere, ∀ j, N≤j → |diff G H δ j ω| ≤ M*A :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hN j hj
    filter_upwards [hf,hp] with ω hj ht'
    exact le_of_tendsto ht'.abs ((eventually_ge_atTop N).mono hj)
  rw [← integral_zero (sphere (0:E) 1) ℝ (μ:=μ.toSphere)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M*A+M*A)
    (Eventually.of_forall fun j => ?_) ?_ (integrable_const _) ?_
  · exact (continuous_abs.measurable.comp_aemeasurable ((hm j).sub hl)).aestronglyMeasurable
  · filter_upwards [he] with j hj
    filter_upwards [hj,hk] with ω hj' hk'
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hj' hk')
  filter_upwards [hp] with ω hω
  simpa using (hω.sub_const (K.r ω*w ω)).abs

end Planar.LY
