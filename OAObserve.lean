import OANormal
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

variable {A B C : ℕ → Set (Space 2)} {K : Set (Space 2)} {w : ℕ → Space 2}
  {δ : ℕ → ℝ} {z : Space 2} {W : Edge 2} {R D : ℝ}

def Observed (A B C : ℕ → Set (Space 2)) (K : Set (Space 2))
    (w : ℕ → Space 2) (δ : ℕ → ℝ) (z : Space 2) (W : Edge 2) :=
  (∀ᶠ j in atTop, Integrable (pairError (A j) (B j) (C j) K (w j) z (δ j) W) (σ 2)) ∧
  Tendsto (fun j => ∫ ω, pairError (A j) (B j) (C j) K (w j) z (δ j) W ω ∂σ 2) atTop (𝓝 0)

theorem Observed.subseq (h : Observed A B C K w δ z W) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ ω ∂σ 2,
      Tendsto (fun j => let i := p (q j); pairChange (A i) (B i) (w i) (δ i) (nu (C i) z ω))
        atTop (𝓝 (nu K z ω (W ω))) := by
  obtain ⟨q,hq,hg⟩ := ae_extract (f:=fun j =>
    pairError (A (p j)) (B (p j)) (C (p j)) K (w (p j)) z (δ (p j)) W)
    (fun _ _ => abs_nonneg _) (hp.tendsto_atTop.eventually h.1) (h.2.comp hp.tendsto_atTop)
  refine ⟨q,hq,?_⟩
  filter_upwards [hg] with ω hu
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact hu

end Planar.OA
