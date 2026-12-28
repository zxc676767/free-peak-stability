import JPCert

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JD
open QP
variable {n : ℕ} {ν : Measure (Vec n)}


def avg (ν : Measure (Vec n)) (x : Vec n) (r : ℝ) :=
  ν.real (Metric.closedBall x r) / volume.real (Metric.closedBall x r)

end Planar.JD
