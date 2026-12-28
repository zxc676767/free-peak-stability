import BEXResult
import BEHResult
import BEPResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEA
open Dimension NP NJ OP
variable {m : ℕ} {s c ε M τ : ℝ} {K A B X : Set (Space (m+2))} {p : Space (m+2)}
    {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

/-- A uniform bound independent of the stage and number of facets. -/
def cap (m : ℕ) (s c : ℝ) :=
  1+|YH.price (m+2) s (-c)|+|YH.price (m+2) s c|+|ICZ.priceStar (m+2) s c|

theorem cap_pos (m : ℕ) (s c : ℝ) : 0<cap m s c := by
  unfold cap
  positivity

/-- A single certificate attaining the recovered price and testing every support.
The final inequality quantifies over all test sets so that translation of X
does not require choosing a new certificate. -/
def Built (s c : ℝ) (K A B X : Set (Space (m+2))) (p : Space (m+2)) (ε M τ : ℝ) : Prop :=
  PR.Solid X ∧ ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (m+2)) (μ α w : ι → ℝ),
    BCW.Facets K l (fun _ => 1) μ ∧
    BCW.Facets X l w (fun i => (1-τ*α i)*μ i) ∧
    (∀ i, |α i|≤M) ∧ (∑ i, μ i*α i=0) ∧
    (∑ i, μ i*α i*(supVal B (l i)-supVal A (l i)))=
      BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) ∧
    ∀ Y : Set (Space (m+2)), (∑ i, μ i*α i*supVal Y (l i))≤
      BEO.value s c K (BEO.field K Y) (BDN.artificial K p ε)

end Planar.BEA
