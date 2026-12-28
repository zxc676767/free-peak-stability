import LIProfiles

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

def Beam (n : ℕ) : Prop :=
  ∀ A B : Set (LI.E n), IsCompact A → Convex ℝ A → IsCompact B → Convex ℝ B →
    LI.base A = LI.base B → volume.real A = 1 → volume.real B = 1 →
    ∃ z : ℝ, volume.real (A \ ((fun p : LI.E n => ((0 : LI.Z n),z)+p) '' B)) ≤
      (2000*2^n : ℝ)*Real.sqrt (volume.real (LI.middle A B)-1)

end Planar.LK
