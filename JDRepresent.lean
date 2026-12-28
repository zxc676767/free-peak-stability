import JDUnit
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Real finite-measure L¹ duality in the normalization needed for polar
testing. We restrict to L², test both signs on indicators, clip the
representative on a null set, then use closed-subspace induction. -/
theorem represent (L : Lp ℝ 1 μ →L[ℝ] ℝ) (hb : ∀ u, |L u| ≤ ‖u‖) :
    ∃ l : Test Ω, ∀ u, l.eval μ u = L u := by
  let F := L.comp (embed μ)
  let w := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm F
  have hF (u : Lp ℝ 2 μ) : ∫ x, w x * u x ∂μ = L (embed μ u) := by
    have h : inner (𝕜 := ℝ) w u = F u := InnerProductSpace.toDual_symm_apply
    rw [L2.inner_def] at h
    simpa only [RCLike.inner_apply',conj_trivial] using h
  have hi (s : Set Ω) (hs : MeasurableSet s) (hm : μ s < ∞) :
      |∫ x in s, w x ∂μ| ≤ ∫ _ in s, (1:ℝ) ∂μ := by
    let u := indicatorConstLp (μ:=μ) 2 hs hm.ne (1:ℝ)
    have hu : ⇑u =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have h1 : ∫ x in s, w x ∂μ = L (embed μ u) := by
      rw [← hF,← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases h : x ∈ s <;> simp [hx,h]
    rw [h1]
    refine (hb _).trans (le_of_eq ?_)
    rw [L1.norm_eq_integral_norm,← integral_indicator hs]
    apply integral_congr_ae
    have h2 : ⇑(embed μ u) =ᵐ[μ] _ := (forget_ae μ u).trans hu
    filter_upwards [h2] with x hx
    by_cases h : x ∈ s <;> simp [hx,h]
  have hw := (Lp.memLp w).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have he : ∀ᵐ x ∂μ, |w x| ≤ 1 := by
    have h₁ := ae_le_of_forall_setIntegral_le hw (integrable_const (1:ℝ))
      (fun s hs hm => (abs_le'.mp (hi s hs hm)).1)
    have h₂ := ae_le_of_forall_setIntegral_le hw.neg (integrable_const (1:ℝ))
      (fun s hs hm => by simp only [Pi.neg_apply,integral_neg]; exact (abs_le'.mp (hi s hs hm)).2)
    filter_upwards [h₁,h₂] with x hx hx'
    exact abs_le'.mpr ⟨hx,hx'⟩
  let g := (Lp.memLp w).1.aemeasurable
  let b := g.mk w
  have hm : Measurable b := g.measurable_mk
  let l : Test Ω := ⟨fun x => max (-1) (min 1 (b x)),
    measurable_const.max (measurable_const.min hm),fun x =>
      abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hl : l.f =ᵐ[μ] w := by
    filter_upwards [he,g.ae_eq_mk] with x hx hx'
    change max (-1) (min 1 (g.mk w x)) = _
    rw [← hx',min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  refine ⟨l,Lp.induction ENNReal.one_ne_top (fun u => l.eval μ u = L u) ?_ ?_ ?_⟩
  · intro c s hs hm'
    let u := indicatorConstLp (μ:=μ) 2 hs hm'.ne c
    have eq : indicatorConstLp (μ:=μ) 1 hs hm'.ne c = embed μ u := by
      exact Lp.ext (indicatorConstLp_coeFn.trans
        ((forget_ae μ u).trans indicatorConstLp_coeFn).symm)
    change l.eval μ (indicatorConstLp (μ:=μ) 1 hs hm'.ne c) =
      L (indicatorConstLp (μ:=μ) 1 hs hm'.ne c)
    rw [eq,← hF,Test.eval_eq]
    exact integral_congr_ae (hl.mul (forget_ae μ u))
  · intro f g' hf hg _ h₁ h₂
    rw [map_add,map_add,h₁,h₂]
  · exact isClosed_eq (l.eval μ).continuous L.continuous

theorem separate_L1 {S : Set (Lp ℝ 1 μ)} (hc : Convex ℝ S) {d : ℝ}
    (hd : ∀ x ∈ S, d ≤ ‖x‖) : ∃ l : Test Ω, ∀ x ∈ S, d ≤ l.eval μ x := by
  obtain ⟨L,hL,h⟩ := separator hc hd
  obtain ⟨l,hl⟩ := represent L hL
  exact ⟨l,fun x hx => by rw [hl]; exact h x hx⟩

end Planar.JD

