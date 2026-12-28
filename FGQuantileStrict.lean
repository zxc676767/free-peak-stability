import FGQuantile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {A B : Set Ω} {q : ℝ}

variable {E : ℝ → Set Ω}

/-- Take Z to be the random variable divided by its mean. E c is the event
below the (1+c)/2 quantile of its size-biased distribution. -/
structure QuantileData (μ : Measure Ω) (Z : Ω → ℝ) (E : ℝ → Set Ω) (F : ℝ → ℝ) : Prop where
  int : Integrable Z μ
  meas : ∀ c ∈ Icc (-1:ℝ) 1, MeasurableSet (E c)
  bias : ∀ c ∈ Icc (-1:ℝ) 1, (∫ ω in E c, Z ω ∂μ) = (1+c)/2
  formula : ∀ c ∈ Icc (-1:ℝ) 1, F c = 2 * μ.real (E c)-1-c
  upper : E 1 = univ
  split : ∀ c ∈ Ioo (-1:ℝ) 1, ∃ q : ℝ, 0 < q ∧
    ∀ᵐ ω ∂μ, (ω ∈ E c → Z ω < q) ∧ (ω ∉ E c → q < Z ω)

theorem QuantileData.tangent (h : QuantileData μ Z E F) (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ m : ℝ, ∀ y ∈ Icc (-1:ℝ) 1, y ≠ x → F y < F x + m*(y-x) := by
  obtain ⟨q,hq,ha⟩ := h.split _ hx
  refine ⟨1/q-1,?_⟩
  intro y hy hne
  have hx' := Ioo_subset_Icc_self hx
  have h₁ : (∫ ω in E y, Z ω ∂μ) ≠ ∫ ω in E x, Z ω ∂μ := by
    rw [h.bias _ hy,h.bias _ hx']
    exact fun he => hne (by linarith only [he])
  have h₂ := quantile_gain h.int (h.meas _ hy) (h.meas _ hx') ha h₁
  rw [h.bias _ hy,h.bias _ hx'] at h₂
  rw [h.formula _ hy,h.formula _ hx']
  field_simp
  rw [lt_div_iff₀ hq]
  linarith only [h₂]

theorem QuantileData.strict (h : QuantileData μ Z E F) :
    StrictConcaveOn ℝ (Icc (-1:ℝ) 1) F := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb he
  simp only [smul_eq_mul]
  have hm : a*x+b*y ∈ Ioo (-1:ℝ) 1 ∧ x ≠ a*x+b*y ∧ y ≠ a*x+b*y := by
    rcases lt_or_gt_of_ne hxy with hlt|hlt
    · have h₁ : x < a*x+b*y := by linarith only [mul_lt_mul_of_pos_left hlt hb,congrArg (· * x) he]
      have h₂ : a*x+b*y < y := by linarith only [mul_lt_mul_of_pos_left hlt ha,congrArg (· * y) he]
      exact ⟨⟨hx.1.trans_lt h₁,h₂.trans_le hy.2⟩,h₁.ne,h₂.ne'⟩
    have h₁ : y < a*x+b*y := by linarith only [mul_lt_mul_of_pos_left hlt ha,congrArg (· * y) he]
    have h₂ : a*x+b*y < x := by linarith only [mul_lt_mul_of_pos_left hlt hb,congrArg (· * x) he]
    exact ⟨⟨hy.1.trans_lt h₁,h₂.trans_le hx.2⟩,h₂.ne',h₁.ne⟩
  obtain ⟨m,h₁⟩ := h.tangent hm.1
  have h₂ := add_lt_add (mul_lt_mul_of_pos_left (h₁ _ hx hm.2.1) ha)
    (mul_lt_mul_of_pos_left (h₁ _ hy hm.2.2) hb)
  linarith only [h₂,congrArg (· * F (a*x+b*y)) he,congrArg (· * (m*(a*x+b*y))) he]

end Planar.FG

