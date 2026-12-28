import PLApprox
import PLWindow
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PL
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

theorem localize (K : Profile₂) (ha : MeasurableSet A) (hc : IsClosed C) (hd : Disjoint C A)
    {g : Dir 2 → ℝ} (hg : Integrable g (σ 2))
    (hh : ∀ f : Dual 2 → ℝ, Continuous f → (∀ p, f p∈Icc (0:ℝ) 1) → EqOn f 0 C →
      (∫ ω, f (normal K ω)*g ω ∂σ 2)≤0) :
    (∫ ω in normal K ⁻¹' A, g ω ∂σ 2) ≤ 0 := by
  let n := (norm_meas K).mk (normal K)
  have hn : Measurable n := (norm_meas K).measurable_mk
  have he : normal K =ᵐ[σ 2] n := (norm_meas K).ae_eq_mk
  have hs : normal K ⁻¹' A =ᵐ[σ 2] n ⁻¹' A := by
    filter_upwards [he] with ω hw
    change (normal K ω ∈ A) = (n ω ∈ A)
    rw [hw]
  rw [setIntegral_congr_set hs,←integral_indicator (hn ha)]
  obtain ⟨f,hb,hg',hf⟩ := approximation ((σ 2).map n) ha hc hd
  have ht := ae_of_ae_map hn.aemeasurable hf
  have hj (j : ℕ) := hh _ (f j).continuous (hb j) (hg' j)
  refine le_of_tendsto (f:=fun j => ∫ ω, f j (normal K ω)*g ω ∂σ 2) ?_ (show ∀ᶠ j in atTop, (∫ ω, f j (normal K ω)*g ω ∂σ 2) ≤ 0 from Eventually.of_forall hj)
  refine tendsto_integral_of_dominated_convergence (F:=fun j ω => f j (normal K ω)*g ω) (fun ω => ‖g ω‖) ?_ hg.norm ?_ ?_
  · exact fun j => ((f j).continuous.measurable.comp_aemeasurable
      (norm_meas K)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro j
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb j _).1,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb j _).2
  filter_upwards [he,ht] with ω hw hu
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu] with j hj
  rw [hw,hj]
  by_cases hx : n ω ∈ A <;> simp [hx]
end Planar.PL
