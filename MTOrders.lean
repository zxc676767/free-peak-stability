import MTBase
import BPChange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


def orderTest (s : ℝ) (q : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i+1, t => if q i = 1 then BP.time s t else Real.exp ((1-q i)*BP.time s t)

def weight (s t : ℝ) := Real.exp ((s-1)*BP.time s t)

end Planar.MT
