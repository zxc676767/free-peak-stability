import DimensionPeak

/-! Positive-volume Euclidean homothety criterion, with both coefficients
and the reference body's volume kept explicit. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension

def HomRigidity (n : ℕ) : Prop :=
  ∀ {K L S : Set (Space n)} {a b r : ℝ},
    IsCompact K → IsCompact L → IsCompact S →
    Convex ℝ K → Convex ℝ L → Convex ℝ S →
    0 < volume.real K → 0 < volume.real L →
    0 < a → 0 < b → a+b=1 →
    (∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ S) →
    r ∈ Ioo (0:ℝ) 1 →
    volume.real L = r^n * volume.real K →
    volume.real S ≤ (a+b*r)^n * volume.real K →
    ∃ z : Space n, L = dilate K z r

end Planar.PR
