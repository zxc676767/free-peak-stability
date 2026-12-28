import FixedMoments

/-! Unconditional matching of the hinge ratio, including the reciprocal
exponent q=1. The derivative numerator is a strict moment determinant. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
variable {a q v : ℝ}

theorem tailPow_deriv (q : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (tailPow q) (-(a^(q-2))) a := by
  have hm : Measurable (fun t : ℝ => t^(q-2)) := measurable_id.pow_const _
  exact intervalIntegral.integral_hasDerivAt_left
    ((pow_cont_pos q 1 ha.1).intervalIntegrable_of_Icc ha.2.le)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (Real.continuousAt_rpow_const a _ (Or.inl ha.1.ne'))

theorem rho_hinge_deriv (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => rho q (hinge x)) (-(q * tailPow q a)) a := by
  have h := ((tailPow_deriv (q+1) ha).sub ((hasDerivAt_id' a).mul
    (tailPow_deriv q ha))).const_mul q
  have he : (fun x => rho q (hinge x)) =ᶠ[𝓝 a]
      (fun x => q * (tailPow (q+1) x - x*tailPow q x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact rho_hinge_tail hq hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  rw [show q+1-2 = q-2+1 by ring,Real.rpow_add_one ha.1.ne']
  ring

theorem pi_hinge_deriv (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => piM q (hinge x)) (-((q+1) * tailPow (q+1) a)) a := by
  simpa only [rho,add_sub_cancel_right,piM] using
    rho_hinge_deriv (by linarith : 0 < q+1) ha

theorem rho_hinge_cont (hq : 0 < q) :
    ContinuousOn (fun x => rho q (hinge x)) (Ico (0:ℝ) 1) := by
  have hi : Integrable (fun t : ℝ => q*t^(q-1)) unitM := by
    simpa only [mul_one] using nice_one.ir hq
  refine continuousOn_of_dominated
    (fun x hx => ((nice_hinge hx.1).ir hq).aestronglyMeasurable) ?_ hi ?_
  · intro x hx
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    have hp := (hinge_mem hx.1 t ht)
    have hn := mul_nonneg hq.le (Real.rpow_nonneg ht.1.le (q-1))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn hp.1)]
    exact mul_le_of_le_one_right hn hp.2
  · filter_upwards with t
    unfold hinge
    fun_prop

theorem pi_hinge_cont (hq : 0 < q) :
    ContinuousOn (fun x => piM q (hinge x)) (Ico (0:ℝ) 1) := by
  simpa only [rho,add_sub_cancel_right,piM] using
    rho_hinge_cont (by linarith : 0 < q+1)

theorem rho_hinge_zero (hq : 0 < q) : rho q (hinge 0) = 1 := by
  rw [show hinge 0 = fun _ => (1:ℝ) by funext t; simp [hinge],rho_one hq]

theorem pi_hinge_zero (hq : 0 < q) : piM q (hinge 0) = 1 := by
  rw [show hinge 0 = fun _ => (1:ℝ) by funext t; simp [hinge],piM_one hq]

theorem ratio_numerator_pos (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < -((q+1)*tailPow (q+1) a) * rho q (hinge a) -
      piM q (hinge a) * (-(q * tailPow q a)) := by
  rw [rho_hinge_tail hq ha,pi_hinge_tail hq ha]
  linarith only [mul_pos (mul_pos hq (show 0 < q+1 by linarith)) (sub_pos.mpr (tailPow_det q ha))]

theorem hinge_ratio_cont (hq : 0 < q) :
    ContinuousOn (fun a => piM q (hinge a)/rho q (hinge a)) (Ico (0:ℝ) 1) := by
  refine (pi_hinge_cont hq).div (rho_hinge_cont hq) ?_
  intro x hx
  rcases hx.1.eq_or_lt with e|hp
  · rw [← e,rho_hinge_zero hq]
    exact one_ne_zero
  · exact (rho_hinge_all_pos hq ⟨hp,hx.2⟩).ne'

theorem hinge_ratio_strict (hq : 0 < q) :
    StrictMonoOn (fun a => piM q (hinge a)/rho q (hinge a)) (Ico (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (hinge_ratio_cont hq) ?_
  intro a ha
  rw [interior_Ico] at ha
  have hd := rho_hinge_all_pos hq ha
  rw [((pi_hinge_deriv hq ha).div (rho_hinge_deriv hq ha) hd.ne').deriv]
  exact div_pos (ratio_numerator_pos hq ha) (sq_pos_of_pos hd)

theorem hinge_excess_pos (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    rho q (hinge a) < piM q (hinge a) := by
  have hh := hinge_ratio_strict hq (left_mem_Ico.mpr zero_lt_one)
    (show a ∈ Ico (0:ℝ) 1 from ⟨ha.1.le,ha.2⟩) ha.1
  dsimp only at hh
  rw [pi_hinge_zero hq,rho_hinge_zero hq,div_one] at hh
  exact (one_lt_div (rho_hinge_all_pos hq ha)).mp hh

theorem hinge_ratio_lower (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    a*(q+1)/q < piM q (hinge a)/rho q (hinge a) := by
  have hd := rho_hinge_all_pos hq ha
  have ht := tailPow_pos q ha
  apply (div_lt_div_iff₀ hq hd).mpr
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [ratio_numerator_pos hq ha,
    mul_pos (mul_pos (show 0 < q+1 by linarith) hd) (sub_pos.mpr (tailPow_lower q ha))]

theorem hinge_ratio_unique_pos (hq : 0 < q) (hv : 1 < v) (hv' : v < (q+1)/q) :
    ∃! a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ piM q (hinge a) / rho q (hinge a) = v := by
  let b := v*q/(q+1)
  have hb : b ∈ Ioo (0:ℝ) 1 :=
    ⟨by have hv0 : 0 < v := zero_lt_one.trans hv; unfold b; positivity,
      (div_lt_one (by linarith : 0 < q+1)).mpr ((lt_div_iff₀ hq).mp hv')⟩
  have hl : v < piM q (hinge b) / rho q (hinge b) := by
    calc
      _ = b*(q+1)/q := by unfold b; field_simp
      _ < _ := hinge_ratio_lower hq hb
  have hs : Icc (0:ℝ) b ⊆ Ico 0 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt hb.2⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo hb.1.le ((hinge_ratio_cont hq).mono hs)
    (show v ∈ Ioo (piM q (hinge 0)/rho q (hinge 0)) (piM q (hinge b)/rho q (hinge b))
      from ⟨by rw [pi_hinge_zero hq,rho_hinge_zero hq,div_one]; exact hv,hl⟩)
  refine ⟨a,⟨⟨ha.1,ha.2.trans hb.2⟩,he⟩,?_⟩
  intro x hx
  exact (hinge_ratio_strict hq).injOn ⟨hx.1.1.le,hx.1.2⟩
    ⟨ha.1.le,ha.2.trans hb.2⟩ (hx.2.trans he.symm)

end Planar
