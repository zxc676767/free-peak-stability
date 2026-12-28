import LRDifferential
import LRIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

/-- The Jacobian energy bound, independent of dimension. Only the cut
inequality and differential information on the pair are used. -/
theorem energy (hC : IsCompact C) (hv : volume.real C ≤ 2)
    (hx : LipschitzWith 2 X) (hy : LipschitzWith 2 Y)
    (hs : ∀ x, X x + Y x = 2 • x)
    (hSym : ∀ x, DifferentiableAt ℝ X x →
      ∀ u v, ⟪fderiv ℝ X x u, v⟫_ℝ = ⟪u, fderiv ℝ X x v⟫_ℝ)
    (hh : ∀ S ⊆ C, MeasurableSet S →
      (1:ℝ≥0∞) ≤ volume (X '' S) + volume (Y '' (C \ S))) :
    (∫ x in C, ‖fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)‖) ≤
      2*Real.sqrt (volume.real C - 1) :=
  integral_bound hC hv (gap_int hC hx)
    (fun _ => le_min (abs_nonneg _) (abs_nonneg _))
    (ae_estimate hx hy hs hSym) (one_le_min hC.measurableSet hx hy hh)

end Planar.LR
