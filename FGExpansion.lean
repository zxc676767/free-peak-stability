import FGMixture
import FGVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

open ND Dimension

/-- Variance expansion for an actual family of densities in dimensions
n=m+2. The hypothesis is the polynomial identity for the Lebesgue volumes
of the level sets. Neither the peak nor any moment identity is assumed.
Construction of the family and the convex-geometric formula for the
coefficients are separate from this analytic implication. -/
theorem expansion (hs : 0 < 1+((m+2:ℕ):ℝ)*s)
    (x z V₀ : ℝ) (a : ℕ → ℝ) (f : ℝ → Space (m+2) → ℝ)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f t) ∧ ∀ y > 0,
      volume.real (level (f t) y) = V₀*poly m x z a t (T s y)) :
    Tendsto (fun t => V.errorV s (f t)/t^2) (𝓝[>] 0) (𝓝 (x^2-z)) := by
  refine (mixture_limit hs x z a).congr' ?_
  filter_upwards [hf] with t ht
  rw [(volume_rules (P:=poly m x z a t ∘ T s) (by omega) hs ht.1 ht.2).2]

/-- Exact normalized mass for the preceding family. -/
theorem peak_mass (hs : 0 < 1+((m+2:ℕ):ℝ)*s)
    (x z V₀ : ℝ) (a : ℕ → ℝ) (f : ℝ → Space (m+2) → ℝ)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f t) ∧ ∀ y > 0,
      volume.real (level (f t) y) = V₀*poly m x z a t (T s y)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), M (f t)*V₀*series m s x z (rest m s a) t 0=1 := by
  filter_upwards [hf] with t ht
  rw [← poly_moment hs x z a t (by decide : 0 ≤ 2)]
  exact (volume_rules (P:=poly m x z a t ∘ T s) (by omega) hs ht.1 ht.2).1

end Planar.FG
