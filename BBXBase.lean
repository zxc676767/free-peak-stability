import BAVCut
import IPResult
import IPCube
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}

def area (n : ℕ) (ε : ℝ) := ε^(n-1)/((n-1).factorial:ℝ)
def side (n : ℕ) (ε : ℝ) := (2:ℝ)^(n-1)-area n ε

def ordinary (n : ℕ) (s c r : ℝ) :=
  max r 0 * price n s (-c) + max (-r) 0 * price n s c

def contact (n : ℕ) (s c r : ℝ) :=
  max r 0 * price n s (-c) + max (-r) 0 * priceStar n s c

def bill (s ε η c β : ℝ) (x : Space n) :=
  let p := mark n ε
  let r := fun (f : NP.Dual n) => 1-f x-β*(1-f p)
  let q := fun (f : NP.Dual n) => width n η-f x-β*(width n ε-f p)
  side n ε * (∑ i, (ordinary n s c (r (axis i)) + ordinary n s c (r (-axis i)))) +
  area n ε * (contact n s c (q (total n)) + ordinary n s c (q (-total n)))

def marked (n : ℕ) (s ε η : ℝ) :=
  IDE.score n s 0 (area n ε*(η-ε)) (area n ε*(η-ε))

def unmarked (n : ℕ) (s ε η : ℝ) :=
  IDE.score n s 0 (2*area n ε*(η-ε)) 0

end Planar.BBX
