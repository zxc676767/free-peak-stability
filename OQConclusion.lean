import OQSingle

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

/-- No preassigned polynomial bounds or rate of convergence is needed
if the trace comparison holds along every sequence of interior parameters. -/
theorem Moving.sharp (hx : PR.Solid X) (hz : z∈interior X)
    (h : Moving X z k f E) (hs : ∀ j, PR.Solid (S j))
    (ht : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j)
    (hl : ∀ τ : ℕ → ℝ, (∀ j, τ j∈Ioo (0:ℝ) 1) →
      Tendsto (fun j => error k (ON.segment (S j) (T j) (τ j))
        (S j) (T j) z (δ j) f) atTop (𝓝 0))
    (h₁ : ∀ j, volume.real (S j)=1) (h₂ : ∀ j, volume.real (T j)=1)
    (hi : t∈Ioo (0:ℝ) 1)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (δ j) t := by
  choose τ hτ hv using fun j => OQ.select (hs j) (ht j) (h₁ j) (h₂ j) (hd j) hi
  have ht₁ := hi.1
  have ht₂ := sub_pos.mpr hi.2
  have hp : 0<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t) := by positivity
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_iff₀' hp).mpr ha)
  filter_upwards [h.lsc hx hz hs ht hS hT hd hτ (hl τ hτ) hc'] with j hj
  exact ((div_lt_iff₀' hp).mp hc).trans_le
    ((mul_le_mul_of_nonneg_left hj hp.le).trans (hv j))

end Planar.OQ
