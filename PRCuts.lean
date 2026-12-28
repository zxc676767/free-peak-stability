import NDBM

/-! Coordinates for the equality case. The first axis is the chosen
direction for the real-valued projection, the other n coordinates
parametrize its sections. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open ND
variable {n : ℕ} {K L S : Set (Split n)} {a b : ℝ}
def left (K : Set (Split n)) := sInf (Prod.fst '' K)
def right (K : Set (Split n)) := sSup (Prod.fst '' K)
def below (K : Set (Split n)) (t : ℝ) := K ∩ {p | p.1 ≤ t}
def above (K : Set (Split n)) (t : ℝ) := K ∩ {p | t ≤ p.1}

def Rigidity (n : ℕ) : Prop :=
  ∀ {K L S : Set (Split n)}, IsCompact K → IsCompact L → IsCompact S →
    Convex ℝ K → Convex ℝ L → Convex ℝ S → 0 < volume.real K →
    ∀ {a b : ℝ}, 0 < a → 0 < b → a+b=1 →
      (∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ S) →
      volume.real K = volume.real L → volume.real S ≤ volume.real K → ∀ t : ℝ,
      volume.real (below K (t+left K)) = volume.real (below L (t+left L))

end Planar.PR