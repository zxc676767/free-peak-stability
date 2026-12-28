import MTBase

/-! Truncated moment vector for the variation argument. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

def J (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ)
    (R : ℝ → ℝ) (i : Fin (k+1)) := mom I n w (η i.val) R

end Planar.MT
