import Shared
noncomputable section
namespace Planar.Cap

def coeff (n j : ℕ) (p : ℝ) :=
  (∏ i ∈ Finset.range j, (p+(n:ℝ)-(i:ℝ))) / (j.factorial:ℝ)
def P (n : ℕ) (c p : ℝ) := ∑ j ∈ Finset.range (n+1), coeff n j p * c^j

end Planar.Cap
