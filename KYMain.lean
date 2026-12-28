import KYProfile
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

variable [FiniteDimensional ℝ E]

/-- Geometric trial families for the limiting comparison fields. The
only first-order datum required is their radial displacement in L¹. -/
def Realizable (A : Fields σ τ E) (H : Profile σ A.ω) (J : ℕ → Profile σ A.ω)
    (θ : P → ℝ) (δ : ℕ → ℝ) (b : Lp ℝ 1 σ) :=
  ∃ (G : ℕ → Profile σ A.ω) (g : ℕ → Lp ℝ 1 σ),
    Tendsto (fun j => Metric.hausdorffDist H.body (G j).body) atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, A.e ∈ (G j).body ∧
      ∀ᵐ y ∂σ, g j y = θ y * ((G j).r y-(J j).r y)/δ j) ∧
    Tendsto g atTop (𝓝 (b-A.v⁻¹ • A.U))

theorem profile_inputs (H : Profile σ A.ω) (J : ℕ → Profile σ A.ω) (θ : P → ℝ)
    (hω : ∀ᵐ y ∂σ, ‖A.ω y‖ = 1)
    (hD : ∀ᵐ y ∂σ, A.D y = θ y*(H.r y)^2)
    (hJ : Tendsto (fun j => Metric.hausdorffDist H.body (J j).body) atTop (𝓝 0))
    (hc : 0 < C) (hs : ∀ j, 0 < δ j) (hen : en ∈ Icc (0:ℝ) 1)
    (hz : 0 ∈ K) (hk : Convex ℝ K) (hr : ∀ b ∈ K, ∀ c : ℝ, 0 ≤ c → c • b ∈ K)
    (hgeo : ∀ l, LimitPolar A K l →
      (∫ y, alpha l τ y * A.U y ∂σ) ≤ (2*C/A.r)*Real.sqrt en)
    (hd : K ⊆ closure {b | Realizable A H J θ δ b}) :
    A.Inputs (fun j => (J j).support) δ K C en ∧
    Tendsto (fun j => A.data.Q (J j).support) atTop (𝓝 (A.data.Q H.support)) := by
  obtain ⟨m,hm,hm'⟩ := H.lower hω
  let R : Rays A (fun j => (J j).support) :=
    ⟨H.r,fun j => (J j).r,θ,m,hm,hm',hD,Eventually.of_forall
      (fun j => (J j).reciprocity),H.uniform J hω hJ⟩
  refine ⟨inputs_of_radial (R:=R) hc hs hen hz hk hr hgeo
    (hd.trans (closure_mono ?_)),R.lift_limit H.reciprocity⟩
  rintro b ⟨G,g,hG,hg,ht⟩
  refine ⟨fun j => (G j).body,fun j => (G j).r,g,?_,H.uniform G hω hG,ht⟩
  filter_upwards [hg] with j hj
  refine ⟨(G j).hc,(G j).hi,hj.1,?_⟩
  filter_upwards [(G j).ray,hj.2] with y hy hy'
  exact ⟨hy.1,hy.2.1,hy.2.2,hy'⟩

end Planar.KY

