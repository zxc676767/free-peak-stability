import HCDual

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} [∀ j, IsProbabilityMeasure (μ j)]
variable {α G : ℕ → Ω → ℝ} {Z : ℕ → ℝ → ℝ} {P F : ℕ → ℝ → Ω → ℝ}

/-- Identification step in HPCompact Section 4. Only pointwise convergence
for each fixed perturbation is required. No rate in the body index j is
assumed and no unproved exchange of limits is used. -/
theorem varying_dual {L : ℝ} {A : ℝ → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      Inverse (μ j) d t T (Z j t) (α j) (P j t) (F j t))
    (hG : ∀ j, Integrable (G j) (μ j))
    (hu : ∀ j, ∀ᵐ y ∂μ j, |G j y| ≤ H) (hH : 0 ≤ H)
    (hL : Tendsto (fun j => ∫ y, G j y * α j y ∂μ j) atTop (𝓝 L))
    (hA : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Tendsto (fun j => -(d:ℝ)*(pairing (μ j) (G j) (F j t)/t)) atTop (𝓝 (A t))) :
    Tendsto A (𝓝[>] 0) (𝓝 L) := by
  have ht : Tendsto (fun t : ℝ => 16*d*H*T^2*t) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h₀.const_mul (16*d*H*T^2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h,hA,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)]
    with t h' hA' ht' hi
  refine lt_of_le_of_lt (le_of_tendsto (hA'.dist hL) ?_) hi
  filter_upwards [h'] with j hj
  rw [Real.dist_eq,abs_sub_comm,neg_mul,sub_neg_eq_add]
  exact derivative hj ht' (hG j) (hu j) hH

/-- The dense family Lₘ and its locally uniformly controlled extensions
Uₘ(t) have the same limiting pairing as the transported tests. -/
theorem identify {L M : ℝ} {A : ℝ → ℝ} {L' e : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      Inverse (μ j) d t T (Z j t) (α j) (P j t) (F j t))
    (hG : ∀ j, Integrable (G j) (μ j))
    (hu : ∀ j, ∀ᵐ y ∂μ j, |G j y| ≤ H) (hH : 0 ≤ H)
    (hL : Tendsto (fun j => ∫ y, G j y * α j y ∂μ j) atTop (𝓝 L))
    (hA : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Tendsto (fun j => -(d:ℝ)*(pairing (μ j) (G j) (F j t)/t)) atTop (𝓝 (A t)))
    (hU : ∀ i, Tendsto (U i) (𝓝[>] 0) (𝓝 (L' i)))
    (hM : Tendsto L' atTop (𝓝 M)) (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, dist (U i t) (A t) ≤ e i) :
    M=L := by
  have ht := varying_dual h hG hu hH hL hA
  have hb (i : ℕ) : dist (L' i) L ≤ e i :=
    le_of_tendsto ((hU i).dist ht) (herr i)
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto (hM.dist tendsto_const_nhds) he
    (Eventually.of_forall hb))

end Planar.HC

