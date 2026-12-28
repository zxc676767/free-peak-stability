import BDWBase
import BDSBase
import BDFResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDO
open Dimension NP BCW BDW
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Dual (n+1)} {h m b a : ι → ℝ} {i : ι}
  {K : Set (Space (n+1))} {x : Space (n+1)} {t : ℝ}

def cap (l : ι → Dual (n+1)) (h b a : ι → ℝ) (i : ι) (t : ℝ) :=
  if h i=0 ∧ b i<0 then BDF.cone l h b i t ∩ {x | l i x≤t*a i} else ∅

def gain (n : ℕ) (h m b a : ι → ℝ) (i : ι) :=
  m i * BDS.depth (h i) (b i) / ((n+1:ℕ):ℝ) * BDS.fraction (n+1) (h i) (b i) (a i)

end Planar.BDO
