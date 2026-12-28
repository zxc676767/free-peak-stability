import FSSlopeSmall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

variable {l : ℝ}

theorem wedge_lower (hs : 0 < 1+s) (hl : 0 ≤ l) :
    Real.exp (-((1+s)*l))*l^2/2 ≤ wedge s l := by
  let f (t : ℝ) := wedge s t - Real.exp (-((1+s)*t))*t^2/2
  have hd (t : ℝ) : HasDerivAt f
      ((Real.exp (-s*t)-Real.exp (-((1+s)*t))) -
       (Real.exp (-((1+s)*t))*(t-(1+s)*t^2/2))) t := by
    have hw : HasDerivAt (fun x => Real.exp (-((1+s)*x)))
        (Real.exp (-((1+s)*t))*(-(1+s))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (1+s)).neg.exp
    convert (wedge_deriv s t).sub ((hw.mul ((hasDerivAt_id' t).pow 2)).div_const 2) using 1
    norm_num
    ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-((1+s)*t))).le
    rw [← Real.exp_add,show -((1+s)*t)+t = -s*t by ring] at h₁
    rw [(hd t).deriv]
    linarith only [h₁,mul_nonneg (Real.exp_pos (-((1+s)*t))).le
      (mul_nonneg hs.le (sq_nonneg t))]
  have he := hm left_mem_Ici hl hl
  rw [show f 0 = 0 by simp [f,wedge,T_zero]] at he
  exact sub_nonneg.mp he

end Planar.FS
