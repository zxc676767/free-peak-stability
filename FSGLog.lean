import FSGBase
import FHPoly

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSG
open BP
variable {s l a b t x y z : ℝ}

theorem logbound_strict (hz : 0 < z) (hc : z^2 ≤ 2) :
    z-1+Real.exp (-z) < Real.log (1+z^2/2) := FH.exp_upper hz hc

theorem logbound (hz : 0 ≤ z) (hc : z^2 ≤ 2) :
    z-1+Real.exp (-z) ≤ Real.log (1+z^2/2) := by
  rcases hz.eq_or_lt with hz|hz
  · subst z
    norm_num
  exact (logbound_strict hz hc).le

end Planar.FSG

