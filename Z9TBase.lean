import Z9RBase
import Z9SMoment
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1


def Y (f : Space n → ℝ) (w u : ℝ) :=
  w*(JA.quantile (Z9R.original f) u - BL.mean f)
def C (f : Space n → ℝ) (w p : ℝ) :=
  ∫ u in Ioi p, Y f w u ∂unitM
def G (n : ℕ) (p : ℝ) :=
  ∫ u in Ioi p, (JA.quantile (JA.law (n:ℝ)) u - n) / Real.sqrt n ∂unitM

def Contract (f : Space n → ℝ) :=
  MonotoneOn (fun t => JA.quantile (JA.law (n:ℝ)) t -
    JA.quantile (Z9R.original f) t) (Ioo (0:ℝ) 1)

structure Four (f : Space n → ℝ) (b w : ℝ) : Prop where
  upper : ∀ p ∈ I, C f w p ≤ G n p
  positive : ∀ p ∈ I, 0 < C f w p
  concave : ∀ p ∈ I, 2*C f w (1/2)*min p (1-p) ≤ C f w p
  first : ∀ p ∈ I, G n p^2-p*(1-p)*(1-b) ≤ C f w p^2

end Planar.Z9T