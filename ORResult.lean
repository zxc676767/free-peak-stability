import ORTransfer
import ORLocal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open OP

theorem interior_lsc (h : Aligned X S T H δ f)
    (hE : Moving X 0 2 f E) {κ : ℝ} (hk : 0<κ)
    (hi : ∀ j, κ≤τ j) (hi' : ∀ j, κ≤1-τ j) (ha : a<E) :
    ∀ᶠ j in atTop, a≤energy (S j) (T j) (2*δ j) (τ j) :=
  hE.lsc h.body h.center h.left h.right h.nearA h.nearB
    (fun j => mul_pos (by norm_num) (h.pos j))
    (fun j => ⟨hk.trans_le (hi j), by linarith only [hi' j,hk]⟩)
    (transfer h hk hi hi') ha

/-- Sharp second-order lower estimate. The strong midpoint trace and
the integrated radial deficit are the only analytic inputs from Aligned. -/
theorem sharp (h : Aligned X S T H δ f)
    (hE : Moving X 0 2 f E) (hi : t∈Ioo (0:ℝ) 1)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<ON.excess (S j) (T j) (2*δ j) t :=
  local_transfer h.body h.center hE h.left h.right h.nearA h.nearB
    (fun j => mul_pos (by norm_num) (h.pos j)) h.unitA h.unitB
    (fun _ hk _ hi hi' => transfer h hk hi hi') hi ha

theorem sharp_finite (h : Aligned X S T H δ f)
    (hE : FiniteTest X 0 2 f E) (hi : t∈Ioo (0:ℝ) 1)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a<ON.excess (S j) (T j) (2*δ j) t :=
  sharp h ((finite_iff h.body (good_two h.square)).mp hE) hi ha

end Planar.OR
