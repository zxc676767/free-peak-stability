import LIProfiles

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

def Shift (n : ℕ) : Prop :=
  ∀ A B : Set (LI.E n), IsCompact A → Convex ℝ A → IsCompact B → Convex ℝ B →
    LI.base A = LI.base B → volume.real A = 1 → volume.real B ≤ 1 →
    volume.real (LI.middle A B) ≤ 2 →
    ∃ z : ℝ, volume.real (A \ ((fun p : LI.E n => ((0 : LI.Z n),z)+p) '' B)) ≤
      (8000*2^n : ℝ)*Real.sqrt (volume.real (LI.middle A B)-(1+volume.real B)/2) +
        |1-volume.real B|

def Upper (n : ℕ) (C : ℝ) : Prop :=
  ∀ A B : Set (LI.E n), IsCompact A → Convex ℝ A → IsCompact B → Convex ℝ B →
    volume.real A = 1 → volume.real B = 1 → volume.real (LI.middle A B) ≤ 2 →
    ∀ r : ℝ, 0<r → r≤1 →
      volume.real (LI.middle A (r • B)) ≤ ((1+r)/2)^(n+1) +
        C*(volume.real (LI.middle A B)-1)

def Gap (n : ℕ) : Prop :=
  ∀ r : ℝ, 0<r → r≤1 →
    (1-r^(n+1))^2 ≤ 8*((n+1:ℕ):ℝ)^2 * ((1+r^(n+1))/2-((1+r)/2)^(n+1))

end Planar.LL
