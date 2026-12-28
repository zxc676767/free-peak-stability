import XYBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


theorem quad_exp (hx : 0≤x) : 1+x+x^2/2≤Real.exp x := by
  let f := fun t : ℝ => Real.exp t - (1+t+t^2/2)
  have hd (t : ℝ) : HasDerivAt f (Real.exp t - (1+t)) t := by
    convert (Real.hasDerivAt_exp t).sub (((hasDerivAt_id' t).const_add 1).add
      (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    ring
  have h : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => Real.exp t - (1+t)) (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by dsimp;linarith only [Real.add_one_le_exp t])
  simpa [f] using h (show (0:ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hx) hx

theorem secant_exp : Monotone (fun t : ℝ => t*(1+Real.exp t)-2*(Real.exp t-1)) := by
  let f := fun t : ℝ => t*(1+Real.exp t)-2*(Real.exp t-1)
  have hd (t : ℝ) : HasDerivAt f (1+(t-1)*Real.exp t) t := by
    convert ((hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).const_add 1)).sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul 2) using 1
    ring
  have h : MonotoneOn f univ := monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => 1+(t-1)*Real.exp t) convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by
      intro t _
      dsimp
      have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
      linarith only [hu])
  exact fun _ _ hx => h (mem_univ _) (mem_univ _) hx

theorem trap (hx : 0≤x) (s : ℝ) : 2*T s x ≤ x*(1+Real.exp (-s*x)) := by
  have he := decay s x
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have h := secant_exp (mul_nonneg (neg_nonneg.mpr hs.le) hx)
    simp only [Real.exp_zero,← he] at h
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hs)
    rw [←he]
    linarith only [h]
  · subst s
    simp [T]; linarith
  have h := secant_exp (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hx)
  simp only [Real.exp_zero,← he] at h
  apply le_of_mul_le_mul_left _ hs
  rw [←he]
  linarith only [h]

end Planar.XW
