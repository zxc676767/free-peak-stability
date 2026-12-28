import BLModel
import TGGaussian

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.QC
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


def standardized (f : Space n → ℝ) (x : Space n) :=
  (information f x - BL.mean f) / Real.sqrt (BL.variance f)
def cdf (f : Space n → ℝ) (t : ℝ) :=
  (sampling f).real {x | standardized f x ≤ t}
def Phi (t : ℝ) := TG.H t / TG.K
def kol (f : Space n → ℝ) := ⨆ t : ℝ, |cdf f t - Phi t|

end Planar.QC
