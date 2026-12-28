import BPChange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSG
open BP
variable {s l m a b c u v t y : ℝ}

def G (s l : ℝ) :=
  if s ≤ 0 then (1+s)*(l - BP.time s ((1-Real.exp (-((1+s)*l)))/(1+s)))
  else l - Real.log ((1+s)-s*Real.exp (-l))/s

end Planar.FSG
