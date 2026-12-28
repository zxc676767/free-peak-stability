import JWCubic
import HBLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- Six signed facet displacements in unnormalized coordinate units.
The first argument is the input amplitude. The remaining parameters allow
a change of peak, an arbitrary translation, and a free fit in each face. -/
def dx (t c x y z : ℝ) := (speed+2)*t-c-x+k*y+a*z
def dy (t c y z : ℝ) := t-c-y+b*z
def dz (t c z : ℝ) := 2*t-c-z

def total (d e g h i j : ℝ) :=
    Warp.P*d+Warp.Q*e+A1*g+Warp.P*h+Warp.L*i+A0*j

theorem prices_cancel (t c x y z : ℝ) :
    total (X*dx t c x y z) (Y*dy t c y z) (Z1*dz t c z)
      (X*x) (Y0*y) (Z0*z) = 6*Warp.V*numerator*t := by
  have hV := constants.1.ne'
  have hn : 6*Warp.V*numerator = Warp.P*X*speed-Warp.Q*Y := by
    unfold numerator
    field_simp
  rw [hn]
  have ⟨_,h1,h2,h3⟩ := balance
  unfold total dx dy dz
  linear_combination -y*h1 - z*h2 + (2*t-c)*h3

theorem total_mono {d e g h i j d' e' g' h' i' j' : ℝ}
    (hd : d ≤ d') (he : e ≤ e') (hg : g ≤ g') (hh : h ≤ h') (hi : i ≤ i') (hj : j ≤ j') :
    total d e g h i j ≤ total d' e' g' h' i' j' := by
  have hp : 0 ≤ Warp.P := by norm_num [Warp.P,b]
  have hq : 0 ≤ Warp.Q := by norm_num [Warp.Q,Warp.P,Warp.L,a,b,k]
  have hu : 0 ≤ A1 := by norm_num [A1,a,b,k]
  have hv : 0 ≤ A0 := by norm_num [A0,k]
  have hw : 0 ≤ Warp.L := by norm_num [Warp.L,a]
  unfold total
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hd hp) (mul_le_mul_of_nonneg_left he hq))
      (mul_le_mul_of_nonneg_left hg hu)) (mul_le_mul_of_nonneg_left hh hp))
      (mul_le_mul_of_nonneg_left hi hw)) (mul_le_mul_of_nonneg_left hj hv)

end Planar.JW
