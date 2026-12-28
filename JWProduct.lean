import JWRadial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- Distribution of the product ξt with density 2ξ on the unit interval.
The exponent in the radial factor changes from two to three under size bias. -/
def weighted (n : ℕ) (x : ℝ) :=
  ∫ t in Ioi (0:ℝ), pdf n t *
    (∫ r in Ioc (0:ℝ) 1, if r*t ≤ x then (n:ℝ)*r^(n-1) else 0)

theorem radial_inner {n : ℕ} (hn : 0 < n) (hx : 0 < x) (ht : 0 < t) :
    (∫ r in Ioc (0:ℝ) 1, if r*t ≤ x then (n:ℝ)*r^(n-1) else 0) = radial n x t := by
  have h : (fun r : ℝ => if r*t ≤ x then (n:ℝ)*r^(n-1) else 0) =
      (Iic (x/t)).indicator (fun r : ℝ => (n:ℝ)*r^(n-1)) := by
    ext r
    simp [indicator, le_div_iff₀ ht]
  have hi : (Ioc (0:ℝ) 1 ∩ Iic (x/t)) = Ioc 0 (min 1 (x/t)) := by
    ext r
    simp [le_min_iff,and_assoc]
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => s^n) ((n:ℝ)*r^(n-1)) r := by
    simpa using (hasDerivAt_id' r).pow n
  rw [h,setIntegral_indicator measurableSet_Iic,hi,← intervalIntegral.integral_of_le
    (le_min zero_le_one (div_pos hx ht).le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((show Continuous (fun r : ℝ => (n:ℝ)*r^(n-1)) by fun_prop).intervalIntegrable _ _),
    zero_pow hn.ne',sub_zero]
  rfl

theorem weighted_eq {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    weighted n x = cdf n x + pdf n x := by
  rw [weighted,← radial_mass n hx]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [radial_inner hn hx ht]

theorem product_laws (hx : 0 < x) :
    weighted 2 x = cdf 1 x ∧ weighted 3 x = cdf 2 x := by
  rw [weighted_eq (by decide : 0 < 2) hx,weighted_eq (by decide : 0 < 3) hx,
    cdf3 hx.le,cdf2 hx.le,cdf1 hx.le]
  norm_num [pdf,tail2,tail3,Nat.factorial]
  constructor <;> ring
end Planar.JW
