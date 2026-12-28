import Truncated
import Matched

/-! The three tail moments used for the movable hinge in 8.7 and 8.8.
Strict positivity of the associated 2x2 determinant follows by integrating
a nonzero square on the actual truncated interval. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
variable {a q : ℝ}

theorem rho_hinge_tail (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    rho q (hinge a) = q * (tailPow (q+1) a - a*tailPow q a) := by
  rw [rho_hinge_all ha hq,tailPow_next ha hq,mul_sub,mul_div_cancel₀ _ hq.ne']
  linarith only [tailPow_link q ha]

theorem pi_hinge_tail (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    piM q (hinge a) = (q+1) * (tailPow (q+1+1) a - a*tailPow (q+1) a) := by
  rw [← rho_hinge_tail (by linarith : 0 < q+1) ha,rho,add_sub_cancel_right]
  rfl

theorem rho_hinge_all_pos (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) : 0 < rho q (hinge a) := by
  rw [rho_hinge_tail hq ha]
  exact mul_pos hq (sub_pos.mpr (tailPow_lower q ha))

theorem tailPow_drop (q : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    tailPow (q+1) a < tailPow q a := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha.2
    (pow_cont_pos (q+1) 1 ha.1) (pow_cont_pos q 1 ha.1)
  · intro t ht
    have h := ha.1.trans ht.1
    rw [show q+1-2 = q-2+1 by ring,Real.rpow_add_one h.ne']
    exact mul_le_of_le_one_right (Real.rpow_nonneg h.le _) ht.2
  · refine ⟨a,left_mem_Icc.mpr ha.2.le,?_⟩
    rw [show q+1-2 = q-2+1 by ring,Real.rpow_add_one ha.1.ne']
    exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos ha.1 _) ha.2

theorem tailPow_det (q : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    tailPow (q+1) a ^ 2 < tailPow q a * tailPow (q+1+1) a := by
  let m := tailRatio q a
  have hm : a < m := tailRatio_lower q ha
  have hx : 0 < ∫ t in a..(1:ℝ), (t-m)^2*t^(q-2) := by
    refine intervalIntegral.integral_pos ha.2
      (((continuousOn_id.sub continuousOn_const).pow 2).mul (pow_cont_pos q 1 ha.1))
      (fun t ht => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (ha.1.trans ht.1).le _))
      ⟨a,left_mem_Icc.mpr ha.2.le,?_⟩
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hm.ne)) (Real.rpow_pos_of_pos ha.1 _)
  have hi (r : ℝ) : IntervalIntegrable (fun t : ℝ => t^(r-2)) volume a 1 := (pow_cont_pos r 1 ha.1).intervalIntegrable_of_Icc ha.2.le
  have he : (∫ t in a..(1:ℝ), (t-m)^2*t^(q-2)) =
      tailPow (q+1+1) a - 2*m*tailPow (q+1) a + m^2*tailPow q a := by
    unfold tailPow
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi _) ((hi _).const_mul _),
      ← intervalIntegral.integral_add ((hi _).sub ((hi _).const_mul _)) ((hi _).const_mul _)]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [uIcc_of_le ha.2.le] at ht
    have h := (ha.1.trans_le ht.1).ne'
    change (t-m)^2*t^(q-2) = t^(q+1+1-2) - 2*m*t^(q+1-2) + m^2*t^(q-2)
    rw [show q+1+1-2 = q+1-2+1 by ring, Real.rpow_add_one h,
      show q+1-2 = q-2+1 by ring,Real.rpow_add_one h]
    ring
  rw [he] at hx
  have hm' : m * tailPow q a = tailPow (q+1) a :=
    div_mul_cancel₀ _ (tailPow_pos q ha).ne'
  have hh := mul_pos (tailPow_pos q ha) hx
  rw [← hm'] at hh ⊢
  linarith only [hh]

end Planar
