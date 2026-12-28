import ORGeometry
import ORWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
open OP
variable [Nontrivial (Space n)]
variable {W : ℕ → Set (Space n)} {κ M : ℝ} {F : Dir n → ℝ}

theorem weight_close (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (h₁ : ∀ j, 0∈interior (U j)) (h₂ : ∀ j, 0∈interior (V j))
    (hU : Near K U) (hV : Near K V) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ᵐ ω : Dir n ∂σ n, |weight (U j) (V j) ω.1-1|≤ε := by
  filter_upwards [weight_upper hk hz hu hv h₁ h₂ hU hV he,
    weight_upper hk hz hv hu h₂ h₁ hV hU he] with j hj hj'
  filter_upwards [hj,hj'] with ω hh h
  have hl : 1-ε≤weight (U j) (V j) ω.1 := weight_lower he
    (gauge_good (hu j) (h₁ j) (dir_nz ω)) (gauge_good (hv j) (h₂ j) (dir_nz ω)) h
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hh]⟩

theorem loss_small (hk : PR.Solid K) (hz : 0∈interior K)
    (hp : ∀ j, Pair (U j) (V j) (L j))
    (hU : Near K U) (hV : Near K V) (hL : Near K L) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ᵐ ω : Dir n ∂σ n, OP.loss (U j) (V j) (L j) ω.1 ≤ ε := by
  have hc := fun j => (hp j).c
  have h₀ := fun j => (hp j).c0
  filter_upwards [weight_close hk hz (fun j => (hp j).a) hc (fun j => (hp j).a0) h₀
    hU hL (half_pos he),weight_close hk hz (fun j => (hp j).b) hc (fun j => (hp j).b0)
    h₀ hV hL (half_pos he)] with j hj hj'
  filter_upwards [hj,hj'] with ω h h'
  unfold weight at h h'
  rw [OP.loss,reach,reach,add_mul,inv_mul_eq_div,inv_mul_eq_div]
  linarith only [(abs_le.mp h).1,(abs_le.mp h').1]

end Planar.OR
