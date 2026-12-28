import LYBase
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
omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem approx_closed {p : ℕ → E →L[ℝ] ℝ}
    (h : closeTo K G) (hr : Tendsto (fun j => (H j).r ω) atTop (𝓝 (K.r ω)))
    (hp : ∀ j, p j ∈ bodyPolar (G j).body)
    (hy : Tendsto (fun j => (H j).r ω * p j ω.1) atTop (𝓝 1)) (ht : Tendsto p atTop (𝓝 z)) :
    Contact K ω z := by
  constructor
  · intro x hx
    have ha : Tendsto (fun j => p j x) atTop (𝓝 (z x)) :=
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto z).comp ht
    apply le_of_forall_pos_le_add
    intro ε he
    let η := ε/(‖z‖+1)
    have hη : 0<η := by unfold η;positivity
    refine le_of_tendsto ha ?_
    filter_upwards [close_near h hη,ht.norm.eventually_lt_const
      (lt_add_one ‖z‖)] with j hj hj'
    refine (hj.applied (hp j) hx).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left hj'.le hη.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hu : Tendsto (fun j => p j ω.1) atTop (𝓝 (z ω.1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ω.1).continuous.tendsto z).comp ht
  exact tendsto_nhds_unique (hr.mul hu)
    hy

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem approx_limit {p : ℕ → E →L[ℝ] ℝ}
    (h : closeTo K G) (hr : Tendsto (fun j => (H j).r ω) atTop (𝓝 (K.r ω)))
    (hp : ∀ j, p j ∈ bodyPolar (G j).body)
    (hy : Tendsto (fun j => (H j).r ω * p j ω.1) atTop (𝓝 1)) (hz : Regular K ω z) :
    Tendsto p atTop (𝓝 z) := by
  obtain ⟨m,hm,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp K.hi)
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra hf
  have hf' : ∃ᶠ j in atTop, ¬ dist (p j) z < ε := not_eventually.mp hf
  let C := closedBall (0:E →L[ℝ] ℝ) (2/m) \ ball z ε
  have hc : IsCompact C :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have h₁ : ∃ᶠ j in atTop, p j ∈ C := by
    apply (hf'.and_eventually (close_near h (half_pos hm))).mono
    rintro j ⟨hj,hj'⟩
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact hj'.polar_norm hm (half_pos hm).le le_rfl hb (hp j)
    exact fun hh => hj (mem_ball.mp hh)
  obtain ⟨w,hw,φ,hφ,hw'⟩ := hc.tendsto_subseq' h₁
  have ht := hφ.tendsto_atTop
  have heq := hz w (approx_closed (G:=G ∘ φ) (H:=H ∘ φ) ((show Tendsto _ _ _ from h).comp ht)
    (hr.comp ht) (fun j => hp (φ j)) (hy.comp ht) hw')
  exact hw.2 (heq.symm ▸ mem_ball_self he)

end Planar.LY
