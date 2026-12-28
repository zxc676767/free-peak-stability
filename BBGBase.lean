import BAVVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBG
open Dimension ND NP NJ BAV
variable {n : ℕ} {ε u v t r : ℝ}


def capPyr (n : ℕ) (ε u v : ℝ) :=
  {y : Space n | (∀ i, 0≤y i) ∧ ε ≤ total n y ∧ total n y ≤ v ∧
    (∀ i, (u-ε)*y i ≥ (ε/(n:ℝ))*(u-total n y))}

def capPyrOpen (n : ℕ) (ε u v : ℝ) :=
  {y : Space n | (∀ i, 0≤y i) ∧ ε ≤ total n y ∧ total n y < v ∧
    (∀ i, (u-ε)*y i ≥ (ε/(n:ℝ))*(u-total n y))}

def capPrice (n : ℕ) (ε u v : ℝ) :=
  (min u v-ε)^n*(u/(u-ε))^(n-1)/(n.factorial:ℝ)+(v^n-(min u v)^n)/(n.factorial:ℝ)

end Planar.BBG