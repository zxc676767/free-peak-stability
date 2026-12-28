import OACauchy
import OASpan
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}

open KG
variable {e : E ≃L[ℝ] Space 2} {p q : E}
def stepVal (e : E ≃L[ℝ] Space 2) (A : Set (Space 2)) (p q : E) :=
  readout (e ⁻¹' A) p - readout (e ⁻¹' A) q

theorem sharp (hA : PR.Solid A) (hB : PR.Solid B)
    (ha : volume.real A=1) (hb : volume.real B=1)
    (hP : Reads e P p) (hJ : Reads e J q) :
    (mixed A B*stepVal e B p q-stepVal e A p q)^2 ≤
    ((mixed A B)^2-1)*((stepVal e B p q)^2-2*(stepVal e P p q-stepVal e J p q)) := by
  have hd (C) (hc : LH.Body C) : stepVal e C p q=2*mixed C P-2*mixed C J := by
    rw [stepVal,hP.2 _ hc,hJ.2 _ hc]
    ring
  have h := cauchy hA hB hP.1 hJ.1
  simp only [hd A (LH.body hA),hd B (LH.body hB),hd P hP.1,hd J hJ.1,LH.Q,
    LH.diag hA,ha,hb,LH.symm B P,LH.symm B J,LH.symm P J] at h ⊢
  linarith only [h]

theorem numeric {m x y r D d W Z s : ℝ}
    (hl : 1≤m) (hu : m≤3) (he : m-1≤2*D*d^2)
    (hs : 0≤s) (ht : s≤2) (hz : 0≤Z)
    (hy : |y| ≤ s*W) (hr : -(4*Z*s) ≤ r)
    (hc : (m*y-x)^2 ≤ (m^2-1)*(y^2-2*r)) :
    (x-y)^2 ≤ 64*D*(W^2+2*Z)*s*d^2 := by
  have hm : 0 ≤ m^2-1 := by nlinarith
  have hn : m^2-1 ≤ 8*D*d^2 := by nlinarith only [he,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have ha : y^2 ≤ 2*s*W^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith : s^2≤2*s) (sq_nonneg _))
  have hb : (x-y)^2 ≤ 2*(m^2-1)*(2*y^2-2*r) := by
    linarith only [hc,sq_nonneg (m*y-x+(m-1)*y),
      mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg y)]
  calc
    _ ≤ _ := hb
    _ ≤ 2*(m^2-1)*(4*s*W^2+8*Z*s) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha,hr]) (by positivity)
    _ ≤ 2*(8*D*d^2)*(4*s*W^2+8*Z*s) :=
      mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity)
    _ = _ := by ring

end Planar.OA
