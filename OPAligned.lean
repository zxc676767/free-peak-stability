import OPTrace
import OQEnvelope
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


/-- Normalized support trace and limiting geometry, in coordinates in
which the center of the radial chart is zero. The sign of the trace is
the support of B minus the support of A divided by twice the step. -/
structure Aligned (K : Set (Space n)) (A B C : ℕ → Set (Space n))
    (δ : ℕ → ℝ) (f : Dir n → ℝ) : Prop where
  body : PR.Solid K
  center : 0∈interior K
  unit : volume.real K=1
  left : ∀ j, PR.Solid (A j)
  right : ∀ j, PR.Solid (B j)
  unitA : ∀ j, volume.real (A j)=1
  unitB : ∀ j, volume.real (B j)=1
  pos : ∀ j, 0<δ j
  scale : Tendsto δ atTop (𝓝 0)
  midpoint : ∀ j, C j=mid (A j) (B j)
  nearA : Tendsto (fun j => hausdorffDist K (A j)) atTop (𝓝 0)
  nearB : Tendsto (fun j => hausdorffDist K (B j)) atTop (𝓝 0)
  nearC : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0)
  pair : ∀ᶠ j in atTop, Pair (A j) (B j) (C j)
  deficit : ∃ D>0, ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2
  quadratic : ∃ D>0, ∀ᶠ j in atTop,
    (∫ ω : Dir n, loss (A j) (B j) (C j) ω.1 ∂σ n) ≤ D*(δ j)^2
  square : MemLp f 2 (σ n)
  trace : Tendsto (fun j => OQ.error 2 (C j) (A j) (B j) 0 (2*δ j) f) atTop (𝓝 0)

end Planar.OP
