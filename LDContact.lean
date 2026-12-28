import LDVariation

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K : Profile μ} {G : ℕ → Profile μ}
  {ω : sphere (0:E) 1} {z : E →L[ℝ] ℝ}

def Contact (K : Profile μ) (ω : S) (z : E →L[ℝ] ℝ) :=
  z ∈ bodyPolar K.body ∧ K.r ω * z ω.1 = 1

def Regular (K : Profile μ) (ω : S) (z : E →L[ℝ] ℝ) :=
  ∀ w, Contact K ω w → w=z

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem close_near (h : closeTo K G) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ j in atTop, Near K.body (G j).body ε := by
  unfold closeTo at h
  filter_upwards [h.eventually_lt_const he] with j hj
  intro x hx
  have hf := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded K.nonempty
    (G j).nonempty K.hk.isBounded (G j).hk.isBounded
  obtain ⟨y,hy,hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hj hf
  exact ⟨y,hy,hxy.le⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem contact_closed {p : ℕ → E →L[ℝ] ℝ}
    (h : closeTo K G) (hr : Tendsto (fun j => (G j).r ω) atTop (𝓝 (K.r ω)))
    (hp : ∀ j, Contact (G j) ω (p j)) (ht : Tendsto p atTop (𝓝 z)) :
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
    refine (hj.applied (hp j).1 hx).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left hj'.le hη.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hu : Tendsto (fun j => p j ω.1) atTop (𝓝 (z ω.1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ω.1).continuous.tendsto z).comp ht
  exact tendsto_nhds_unique (hr.mul hu)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hp j).2.symm))

omit [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem contact_tendsto {p : ℕ → E →L[ℝ] ℝ}
    (h : closeTo K G) (hr : Tendsto (fun j => (G j).r ω) atTop (𝓝 (K.r ω)))
    (hp : ∀ j, Contact (G j) ω (p j)) (hz : Regular K ω z) :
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
      exact hj'.polar_norm hm (half_pos hm).le le_rfl hb (hp j).1
    exact fun hh => hj (mem_ball.mp hh)
  obtain ⟨w,hw,φ,hφ,hw'⟩ := hc.tendsto_subseq' h₁
  have ht := hφ.tendsto_atTop
  have heq := hz w (contact_closed (G:=G ∘ φ) ((show Tendsto _ _ _ from h).comp ht)
    (hr.comp ht) (fun j => hp (φ j)) hw')
  exact hw.2 (heq.symm ▸ mem_ball_self he)

end Planar.LD

