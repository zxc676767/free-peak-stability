import JHMoments
import Mathlib.Data.Real.Pi.Bounds
import JHLimit

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem scaled_cube (hn : 0 < n) : thirdC n / (Real.sqrt n)^3 =
    2 * (1 / Real.sqrt n) + (1 - 2 * (1 / Real.sqrt n)^2) * (d n / Real.sqrt n)
      - 3 * (d n / Real.sqrt n)^2 * (1/Real.sqrt n) - 2 * (d n / Real.sqrt n)^3 := by
  rw [(centered_cube hn).2]
  have h := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have eq (w x : ℝ) (hw : 0 < w) :
      (2*w^2 + (w^2-2)*x - 3*x^2 - 2*x^3) / w^3 =
        2*(1/w) + (1-2*(1/w)^2)*(x/w) - 3*(x/w)^2*(1/w) - 2*(x/w)^3 := by
    field_simp
    ring
  simpa only [h] using eq (Real.sqrt n) (d n) (by positivity)

theorem third_limit : Tendsto (fun n => thirdC n/(Real.sqrt n)^3) atTop
    (𝓝 (-(Real.sqrt (2/Real.pi))*(4/Real.pi-1))) := by
  have h := (((sqrt_inv.const_mul 2).add
    ((((sqrt_inv.pow 2).const_mul 2).const_sub 1).mul d_limit)).sub
      (((d_limit.pow 2).const_mul 3).mul sqrt_inv)).sub ((d_limit.pow 3).const_mul 2)
  have he : (Real.sqrt (2/Real.pi))^3 = (2/Real.pi) * Real.sqrt (2/Real.pi) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  rw [he] at h
  convert h.congr' (Eventually.mono (eventually_gt_atTop 0) fun n hn =>
    (scaled_cube hn).symm) using 2
  ring

theorem third_limit_neg : -(Real.sqrt (2/Real.pi))*(4/Real.pi-1) < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (sub_pos.mpr ((one_lt_div Real.pi_pos).mpr Real.pi_lt_four))

end Planar.JH
