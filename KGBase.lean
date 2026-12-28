import FPBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG

abbrev E := ℝ × ℝ

/-- Normalized vertical profiles. The lower graph is recorded with a
minus sign, so that both profiles are concave. -/
structure Profile (A : Set E) where
  left : ℝ
  width : ℝ
  pos : 0 < width
  hi : ℝ → ℝ
  lo : ℝ → ℝ
  compact : IsCompact A
  convex : Convex ℝ A
  support : ∀ p ∈ A, p.1 ∈ Icc left (left+width)
  edge : ∀ t ∈ Icc (0:ℝ) 1, -lo t ≤ hi t
  slice : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, (left+width*t,y) ∈ A ↔ y ∈ Icc (-lo t) (hi t)
  concaveHi : ConcaveOn ℝ (Icc 0 1) hi
  concaveLo : ConcaveOn ℝ (Icc 0 1) lo
  measHi : Measurable hi
  measLo : Measurable lo
  intHi : IntegrableOn hi (Icc 0 1)
  intLo : IntegrableOn lo (Icc 0 1)
  area : (∫ t in Icc (0:ℝ) 1, hi t+lo t) * width = volume.real A

end Planar.KG
