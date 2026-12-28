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

theorem integral_error {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {f g : α → ℝ} {ε : ℝ} (hf : Integrable f σ) (hg : Integrable g σ)
    (he : ∀ᵐ x ∂σ, |f x-g x| ≤ ε*|g x|) :
    |(∫ x, f x ∂σ) - ∫ x, g x ∂σ| ≤ ε*(∫ x, |g x| ∂σ) := by
  rw [← integral_sub hf hg,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_ae (hf.sub hg).abs (hg.abs.const_mul _) he

def signed (dual : Bool) (K G H : Profile μ) :=
  ∫ ω, term dual K G H ω ∂μ.toSphere

def total (dual : Bool) (K G H : Profile μ) :=
  ∫ ω, |term dual K G H ω| ∂μ.toSphere

/-- Joint relative estimates for volume and symmetric difference.  The
    error is measured against total variation, allowing a zero signed
    term as well as concentrated perturbations. -/
theorem relative_error (dual : Bool) {K : Profile μ} {G H : ℕ → Profile μ}
    (hG : closeTo K G) (hH : closeTo K H) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j in atTop,
    |μ.real (G j).body - μ.real (H j).body - signed dual K (G j) (H j)| ≤
      ε * total dual K (G j) (H j) ∧
    |cost μ (G j).body (H j).body - total dual K (G j) (H j)| ≤
      ε * total dual K (G j) (H j) := by
  filter_upwards [ae_error dual hG hH hε] with j hj
  have hf : Integrable (fun ω => primitive (dim E) ((G j).r ω) -
      primitive (dim E) ((H j).r ω)) μ.toSphere :=
    (primitive_int (G j)).sub (primitive_int (H j))
  have hg := term_int dual K (G j) (H j)
  constructor
  · rw [mass (G j),mass (H j),← integral_sub (primitive_int _) (primitive_int _)]
    exact integral_error hf hg hj
  rw [cost_eq (G j) (H j)]
  have hu := integral_error (ε:=ε) hf.abs hg.abs (by
    filter_upwards [hj] with ω hω
    rw [abs_abs]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hω)
  simpa only [abs_abs] using hu


theorem variation (dual : Bool) {K : Profile μ} {G H : ℕ → Profile μ}
    (hG : closeTo K G) (hH : closeTo K H) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ j in atTop, 0<δ j) {B : ℝ} (hb : 0<B)
    (h : ∀ᶠ j in atTop, total dual K (G j) (H j) ≤ B*δ j) :
    Tendsto (fun j => (μ.real (G j).body - μ.real (H j).body -
      signed dual K (G j) (H j))/δ j) atTop (𝓝 0) ∧
    Tendsto (fun j => (cost μ (G j).body (H j).body -
      total dual K (G j) (H j))/δ j) atTop (𝓝 0) := by
  have hh (ε : ℝ) (he : 0<ε) : ∀ᶠ j in atTop,
      |(μ.real (G j).body - μ.real (H j).body - signed dual K (G j) (H j))/δ j| < ε ∧
      |(cost μ (G j).body (H j).body - total dual K (G j) (H j))/δ j| < ε := by
    have hp : 0 < ε/2/B := by positivity
    filter_upwards [hδ,h,relative_error dual hG hH hp] with j hj h₁ h₂
    have haux (x : ℝ) (hx : |x| ≤ ε/2/B*total dual K (G j) (H j)) : |x/δ j| < ε := by
      rw [abs_div,abs_of_pos hj,div_lt_iff₀ hj]
      refine (hx.trans (mul_le_mul_of_nonneg_left h₁ hp.le)).trans_lt ?_
      rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']
      exact mul_lt_mul_of_pos_right (half_lt_self he) hj
    exact ⟨haux _ h₂.1,haux _ h₂.2⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hh ε he] with j hj
    simpa only [Real.dist_eq,sub_zero] using hj.1
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hh ε he] with j hj
  simpa only [Real.dist_eq,sub_zero] using hj.2

/-- A symmetric-difference bound itself suffices to control both
    first-order expressions. No uniform integrability is assumed. -/
theorem variation_of_cost (dual : Bool) {K : Profile μ} {G H : ℕ → Profile μ}
    (hG : closeTo K G) (hH : closeTo K H) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ j in atTop, 0<δ j) {B : ℝ} (hb : 0<B)
    (h : ∀ᶠ j in atTop, cost μ (G j).body (H j).body ≤ B*δ j) :
    Tendsto (fun j => (μ.real (G j).body - μ.real (H j).body -
      signed dual K (G j) (H j))/δ j) atTop (𝓝 0) ∧
    Tendsto (fun j => (cost μ (G j).body (H j).body -
      total dual K (G j) (H j))/δ j) atTop (𝓝 0) := by
  refine variation dual hG hH hδ (show 0<2*B by positivity) ?_
  filter_upwards [h,relative_error dual hG hH (by norm_num : (0:ℝ)<1/2)] with j h₁ h₂
  linarith only [h₁,(abs_le.mp h₂.2).1]

end Planar.LD

