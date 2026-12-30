import QFCdf
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B

def score (a : ℝ) := Real.exp (-a) - QC.Phi
  (-(a - 1 + Real.exp (-a)) / Real.sqrt (1 - 2*a*Real.exp (-a) - Real.exp (-a)^2))

end Planar.Z8B
