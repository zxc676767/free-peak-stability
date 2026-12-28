import KYRecovery
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A : Fields σ τ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ}
  {K : Set (Lp ℝ 1 σ)} {C en : ℝ} {l : Test (P × Y)} {a : ℝ}


variable {R : Rays A p}

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem Rays.Realizes.recover [FiniteDimensional ℝ E] {b : Lp ℝ 1 σ}
    (h : R.Realizes δ b) : ∃ F : ℕ → C(E,ℝ), (∀ j, Feasible A.e (F j)) ∧
    Tendsto (fun j => A.field (p j) (δ j) (F j)) atTop (𝓝 b) := by
  obtain ⟨G,s,g,hG,hs,hg⟩ := h
  let T := fun j => Convex ℝ (G j) ∧ 0 ∈ interior (G j) ∧ A.e ∈ G j
  have aux (j : ℕ) : ∃ f : C(E,ℝ), Feasible A.e f ∧ (T j → ∀ y,
      0 < s j y → s j y • A.ω y ∈ G j → s j y • A.ω y ∉ interior (G j) →
      f (A.ω y) = (s j y)⁻¹) := by
    by_cases h : T j
    · obtain ⟨f,hf,h₁,h₂⟩ := support_of_body h.1 h.2.1
      exact ⟨f,⟨hf,h₁ A.e h.2.2⟩,fun _ y => h₂ _ _⟩
    · exact ⟨0,zero_feasible _,fun ht => (h ht).elim⟩
  choose F hF he using aux
  refine ⟨F,hF,R.correction hs ?_ hg⟩
  filter_upwards [hG] with j hj
  filter_upwards [hj.2.2.2] with y hy
  exact ⟨he j ⟨hj.1,hj.2.1,hj.2.2.1⟩ y hy.1 hy.2.1 hy.2.2.1,hy.2.2.2⟩

/-- Taking a near minimizer of distance at each index gives one
diagonal sequence. No uniform dependence on the target is assumed. -/
theorem diagonal_recovery {X Z : Type*} [MetricSpace X] (f : ℕ → Z → X)
    (S : Set Z) (hn : S.Nonempty) {b : X} {D : Set X} (hb : b ∈ closure D)
    (h : ∀ d ∈ D, ∃ u : ℕ → Z, (∀ j, u j ∈ S) ∧
      Tendsto (fun j => f j (u j)) atTop (𝓝 d)) :
    ∃ u : ℕ → Z, (∀ j, u j ∈ S) ∧ Tendsto (fun j => f j (u j)) atTop (𝓝 b) := by
  let T (j : ℕ) := (fun z => dist (f j z) b) '' S
  have hT (j : ℕ) : IsGLB (T j) (sInf (T j)) := by
    refine isGLB_csInf (hn.image _) ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact dist_nonneg
  have hmin (j : ℕ) : ∃ z ∈ S,
      dist (f j z) b < sInf (T j)+1/((j:ℝ)+1) := by
    obtain ⟨_,⟨z,hz,rfl⟩,_,h⟩ := (hT j).exists_between
      (lt_add_of_pos_right _ (by positivity : 0 < 1/((j:ℝ)+1)))
    exact ⟨z,hz,h⟩
  choose u hu hm using hmin
  refine ⟨u,hu,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨d,hd,hd'⟩ := Metric.mem_closure_iff.mp hb _ (by positivity : 0 < ε/3)
  obtain ⟨v,hv,hv'⟩ := h d hd
  filter_upwards [Metric.tendsto_nhds.mp hv' _ (by positivity : 0 < ε/3),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
      (by positivity : 0 < ε/3)] with j hj hj'
  have he' : sInf (T j) ≤ dist (f j (v j)) b := (hT j).1 ⟨_,hv j,rfl⟩
  rw [dist_comm] at hd'
  change 1/((j:ℝ)+1) < ε/3 at hj'
  linarith only [hd',hj,hj',he',hm j,dist_triangle (f j (v j)) d b]

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
/-- Realization on a dense subclass suffices for full recovery. -/
theorem Rays.recovery [FiniteDimensional ℝ E]
    (h : K ⊆ closure {b | R.Realizes δ b}) (b) (hb : b ∈ K) :
    ∃ F : ℕ → C(E,ℝ), (∀ᶠ j in atTop, Feasible A.e (F j)) ∧
      Tendsto (fun j => A.field (p j) (δ j) (F j)) atTop (𝓝 b) := by
  obtain ⟨F,hF,hconv⟩ := diagonal_recovery (fun j => A.field (p j) (δ j))
    {f | Feasible A.e f} ⟨_,zero_feasible A.e⟩ (h hb)
    (fun d hd => Rays.Realizes.recover hd)
  exact ⟨F,Eventually.of_forall hF,hconv⟩

/-- Construct the inputs to the main dual theorem using just a
dual bound, radial recovery on a dense class, and cone structure. -/
theorem inputs_of_radial [FiniteDimensional ℝ E]
    (hc : 0 < C) (hs : ∀ j, 0 < δ j) (hen : en ∈ Icc (0:ℝ) 1)
    (hz : 0 ∈ K) (hk : Convex ℝ K) (hr : ∀ b ∈ K, ∀ c : ℝ, 0 ≤ c → c • b ∈ K)
    (hgeo : ∀ l, LimitPolar A K l →
      (∫ y, alpha l τ y * A.U y ∂σ) ≤ (2*C/A.r)*Real.sqrt en)
    (hd : K ⊆ closure {b | R.Realizes δ b}) :
    A.Inputs p δ K C en := by
  obtain ⟨l,hl,he⟩ := (cone_duality A hz hk hr).1
  exact ⟨hc,hs,hen,hz,hr,he ▸ hgeo l hl,Rays.recovery hd⟩

end Planar.KY

