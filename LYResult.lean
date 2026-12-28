import LYVariation
import LZRealize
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

variable {w : sphere (0:E) 1 → ℝ} {R : ℝ}

/-- Moving Wulff bodies with corrections depending on both the
normalized functional and the point. No regularity of the limiting
convex body or separate convergence of the new bodies is required. -/
theorem construct (hG : closeTo K G) (hR : 0<R) (hA : 0≤A)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hs : ∀ j, δ j*A<1/2) (hb : ∀ j, (G j).body ⊆ closedBall 0 (R/3))
    (hc : ∀ j, ∀ p∈bodyPolar (G j).body, ConcaveOn ℝ (closedBall 0 R) (b j p))
    (hf : ∀ j, Continuous (Function.uncurry (b j)))
    (hu : ∀ j, ∀ p∈bodyPolar (G j).body, ∀ x∈closedBall 0 R, |b j p x| ≤ A)
    (hw : TraceLimit K b w) :
    ∃ H : ℕ → LD.Profile μ,
      (∀ j, (H j).body=wulff (G j).body R (δ j) (b j)) ∧
      Tendsto (fun j => ∫ ω, |diff G H δ j ω-K.r ω*w ω| ∂μ.toSphere)
        atTop (𝓝 0) := by
  choose H h₁ h₂ using fun j =>
    LZ.realize (G j) R A (δ j) (b j) hR (hd j) hA (hs j) (hb j) (hc j) (hf j) (hu j)
  exact ⟨H,h₁,variation hG hA hd ht h₂ hw⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem fixed_trace (K : LD.Profile μ) {f : (E →L[ℝ] ℝ) → E → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    TraceLimit K (fun _ => f) (fun ω => f (normal K ω) (K.r ω • ω.1)) := by
  exact Eventually.of_forall fun _ _ _ hp hx =>
    (hf.tendsto _).comp (hp.prodMk_nhds hx)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem repair_trace (h : TraceLimit K b w) {a : ℕ → (E →L[ℝ] ℝ) → ℝ}
    (ha : ∀ᵐ ω ∂μ.toSphere, ∀ p : ℕ → (E →L[ℝ] ℝ), Tendsto p atTop (𝓝 (normal K ω)) →
      ∀ c<0, ∀ᶠ j in atTop, c ≤ a j (p j)) :
    TraceLimit K (fun j z x => b j z x+max 0 (-a j z)) w := by
  filter_upwards [h,ha] with ω hw ha'
  intro p x hp hx
  have ht : Tendsto (fun j => max 0 (-a j (p j))) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hc => Eventually.of_forall fun j => hc.trans_le (le_max_left _ _),?_⟩
    intro ε he
    filter_upwards [ha' p hp (-ε/2) (by linarith)] with j hj
    exact max_lt he (by linarith)
  simpa using (hw p x hp hx).add ht

end Planar.LY
