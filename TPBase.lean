import BLProjection
import BLLower
import BLGauge

/-! The comparison class consists of all densities of the same peak
with the maximal mean information. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

def dist (s : ℝ) (f : Space n → ℝ) :=
  sInf {v : ℝ | ∃ g, Law s g ∧ M g = M f ∧ BL.mean g = Center.mu n s ∧ v = tv f g}

/-- The profile gauge with a finite upper cutoff when s is positive.
An empty positive-radius set means the gauge is infinite. -/
def gauge (s m : ℝ) (K : Set (Space n)) (z x : Space n) :=
  if (times K z x).Nonempty ∧ s * sInf (times K z x) < 1
  then m * BP.psi s (sInf (times K z x)) else 0

end Planar.TD
