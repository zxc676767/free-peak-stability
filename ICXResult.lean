import ICXPair
import ICXPatch
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICX
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p : Space n}
  {F G : Dir n → ℝ} {D : Dual n → ℝ} {ε : ℝ}

variable {H : Dir n → ℝ}

/-- An unrestricted normal value outside the zero stratum, with two
integrable normal coefficients on it. -/
def value (K : Set (Space n)) (p : Space n) (F G H : Dir n → ℝ) (ω : Dir n) :=
  if ω∈supportMask K p then F ω + IBF.xi K p ω * G ω else H ω

theorem value_eq (K : Set (Space n)) (p : Space n) (F G H : Dir n → ℝ) :
    value K p F G H = fun ω =>
      (supportMask K p).piecewise F H ω +
        IBF.xi K p ω * (supportMask K p).piecewise G 0 ω := by
  funext ω
  by_cases h : ω∈supportMask K p <;> simp [value,h,Set.piecewise]

/-- Approximation of the full angular test in the boundary problem. The
off-stratum data and both on-stratum coefficients may be specified independently. -/
theorem approx_value (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : IntegrableOn F (supportMask K p) (σ n)) (hf : FactoredOn K (supportMask K p) F)
    (hj : IntegrableOn G (supportMask K p) (σ n)) (hg : FactoredOn K (supportMask K p) G)
    (hl : IntegrableOn H (supportMask K p)ᶜ (σ n)) (hh : FactoredOn K (supportMask K p)ᶜ H)
    (hs : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), 0 ≤ F ω)
    (ht : ∀ᵐ ω ∂(σ n).restrict (supportMask K p), G ω ≤ 0) (he : 0<ε) :
    ∃ D E : Dual n → ℝ, Continuous D ∧ Continuous E ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
      (∀ l, E l ≤ 0) ∧ Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
      Integrable (fun ω => E (nu K 0 ω)) (σ n) ∧
      (∫ ω, |value K p F G H ω -
        (D (nu K 0 ω) + IBF.xi K p ω * E (nu K 0 ω))| ∂σ n) < ε := by
  have hm := (mask_compact hz hk p).measurableSet
  have h₀ : FactoredOn K (supportMask K p)ᶜ 0 :=
    ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ => rfl⟩
  rw [value_eq]
  exact approx_pair hk hz hp (Integrable.piecewise hm hi hl) (glue hk hz hf hh)
    (Integrable.piecewise hm hj (integrable_zero _ _ _)) (glue hk hz hg h₀)
    (glue_nonneg hk hz hs H) (glue_nonpos hk hz ht) he

end Planar.ICX
