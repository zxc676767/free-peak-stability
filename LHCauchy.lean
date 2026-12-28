import LHAlgebra
import LHMixed

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

theorem negative (hA : Body A) (hB : Body B) (hP : Body P)
    (h : mixed A B*mixed P B-volume.real B*mixed A P<0) :
    (mixed A B*mixed P B-volume.real B*mixed A P)^2 ≤
      ((mixed A B)^2-volume.real A*volume.real B)*
        ((mixed P B)^2-volume.real P*volume.real B) :=
  one_side (mixed_sq hA hB) (mixed_sq hP hB) h fun _ ht => polar hA hB hP ht

/-- Reverse Cauchy–Schwarz for three planar mixed areas. P may be a
point or a segment. We use the one-sided polynomial test on each of the
three rays, with no smoothness or curvature assumption. -/
theorem cauchy (hA : PR.Solid A) (hB : PR.Solid B) (hP : Body P) :
    (mixed A B*mixed B P-volume.real B*mixed A P)^2 ≤
      ((mixed A B)^2-volume.real A*volume.real B)*
        ((mixed B P)^2-volume.real B*volume.real P) := by
  have h₁ := negative (body hA) (body hB) hP
  have h₂ := negative (body hB) (body hA) hP
  have h₃ := negative (body hA) hP (body hB)
  rw [symm P B,mul_comm (volume.real P) (volume.real B)] at h₁
  rw [symm P A,symm B A,mul_comm (volume.real B) (volume.real A),
    mul_comm (volume.real P) (volume.real A)] at h₂
  exact lorentz hA.pos hB.pos (positive hA hB) (mixed_nn (body hA) hP)
    (mixed_nn (body hB) hP) (mixed_sq (body hA) (body hB)) h₁ h₂ h₃

/-- Squared energy version with the determinant factored exactly. -/
theorem energy (hA : PR.Solid A) (hB : PR.Solid B) (hP : Body P) :
    (mixed A B*mixed B P-volume.real B*mixed A P)^2 ≤
      LA.gap A B*((mixed A B+Real.sqrt (volume.real A)*Real.sqrt (volume.real B))/2)
        *((mixed B P)^2-volume.real B*volume.real P) := by
  have he : (mixed A B)^2-volume.real A*volume.real B =
      LA.gap A B*((mixed A B+Real.sqrt (volume.real A)*Real.sqrt (volume.real B))/2) := by
    have h : (Real.sqrt (volume.real A)*Real.sqrt (volume.real B))^2 =
        volume.real A*volume.real B := by
      rw [mul_pow,Real.sq_sqrt hA.pos.le,Real.sq_sqrt hB.pos.le]
    rw [LA.gap]
    linarith only [h]
  exact (cauchy hA hB hP).trans_eq (congrArg (· * _) he)

end Planar.LH
