import FixedCap

/-! The actual derivative of the sharp ratio for a moving knot. The
calculation uses the square-moment identity, with no differentiability
assumption at a moving cutoff in the integrand. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

def ratioC (q a : ℝ) :=
  (piM q (fun t => (hinge a t)^2) - rho q (hinge a)^2) /
    (piM q (hinge a) - rho q (hinge a))^2

variable {a b q y : ℝ}

theorem hinge_sq_deriv (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => piM q (fun t => (hinge x t)^2))
      (2*(-((q+1)*tailPow (q+1) a) - (a*(q+1)/q)*(-(q*tailPow q a)))) a := by
  have h := (pi_hinge_deriv hq ha).sub ((((hasDerivAt_id' a).mul_const
    (q+1)).div_const q).mul (rho_hinge_deriv hq ha))
  have he : (fun x => piM q (fun t => (hinge x t)^2)) =ᶠ[𝓝 a]
      (fun x => piM q (hinge x)-x*(q+1)/q*rho q (hinge x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact hsq hq hx.1.le
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  rw [rho_hinge_tail hq ha]
  field_simp
  ring

theorem ratioC_deriv (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ratioC q)
      (2 * (rho q (hinge a) + a*(q+1)/q - 1) *
        (-((q+1)*tailPow (q+1) a) * rho q (hinge a) -
          piM q (hinge a) * (-(q * tailPow q a))) /
        (piM q (hinge a) - rho q (hinge a))^3) a :=
  matched_ratio_derivative (rho_hinge_deriv hq ha) (pi_hinge_deriv hq ha)
    (hinge_sq_deriv hq ha) (hsq hq ha.1.le) (hinge_excess_pos hq ha).ne'

theorem tailPow_strict (q : ℝ) : StrictAntiOn (tailPow q) (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  rw [tailPow_split q ha.1 hb hab]
  exact lt_add_of_pos_left _ (intervalIntegral.integral_pos hab
    (pow_cont_pos q b ha.1) (fun _ ht => Real.rpow_nonneg (ha.1.trans ht.1).le _)
    ⟨a,left_mem_Icc.mpr hab.le, Real.rpow_pos_of_pos ha.1 _⟩)

theorem rho_offset (hq : 0 < q) (ha : a ∈ Ioo (0:ℝ) 1) :
    rho q (hinge a) + a*(q+1)/q - 1 = a*(tailPow q (xi q)-tailPow q a) := by
  rw [rho_hinge_all ha hq,show tailPow q (xi q) = 1/q from cutoff_integral hq]
  field_simp
  ring

theorem ratioC_cont (hq : 0 < q) : ContinuousOn (ratioC q) (Ioo (0:ℝ) 1) :=
  fun _ hx => (ratioC_deriv hq hx).continuousAt.continuousWithinAt

theorem ratioC_strict_left (hq : 0 < q) :
    StrictAntiOn (ratioC q) (Ioc (0:ℝ) (xi q)) := by
  have hx := xi_mem hq
  have hs : Ioc (0:ℝ) (xi q) ⊆ Ioo 0 1 := fun _ ha => ⟨ha.1,ha.2.trans_lt hx.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((ratioC_cont hq).mono hs) ?_
  intro a ha
  have ha' := hs (interior_subset ha)
  rw [interior_Ioc] at ha
  rw [(ratioC_deriv hq ha').deriv,rho_offset hq ha']
  have he := sub_neg.mpr (tailPow_strict q ha' hx ha.2)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (by norm_num) (mul_neg_of_pos_of_neg ha.1 he)) (ratio_numerator_pos hq ha'))
    (pow_pos (sub_pos.mpr (hinge_excess_pos hq ha')) _)

theorem ratioC_strict_right (hq : 0 < q) :
    StrictMonoOn (ratioC q) (Ico (xi q) 1) := by
  have hx := xi_mem hq
  have hs : Ico (xi q) 1 ⊆ Ioo (0:ℝ) 1 := fun _ ha => ⟨hx.1.trans_le ha.1,ha.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ((ratioC_cont hq).mono hs) ?_
  intro a ha
  have ha' := hs (interior_subset ha)
  rw [interior_Ico] at ha
  rw [(ratioC_deriv hq ha').deriv,rho_offset hq ha']
  have he := sub_pos.mpr (tailPow_strict q hx ha' ha.1)
  exact div_pos (mul_pos (mul_pos (by norm_num) (mul_pos ha'.1 he))
    (ratio_numerator_pos hq ha')) (pow_pos (sub_pos.mpr (hinge_excess_pos hq ha')) _)

theorem ratioC_unique (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioc (0:ℝ) y)
    (hne : a ≠ min y (xi q)) : ratioC q (min y (xi q)) < ratioC q a := by
  have hx := xi_mem hq
  have hb := lt_min hy.1 hx.1
  rcases lt_or_gt_of_ne hne with h|h
  · exact ratioC_strict_left hq ⟨ha.1,h.le.trans (min_le_right _ _)⟩
      ⟨hb,min_le_right _ _⟩ h
  · have e := (min_lt_iff.mp h).resolve_left (not_lt.mpr ha.2)
    rw [min_eq_right (e.le.trans ha.2)]
    exact ratioC_strict_right hq (left_mem_Ico.mpr hx.2) ⟨e.le,ha.2.trans_lt hy.2⟩ e

theorem ratioC_le (hq : 0 < q) (hy : y ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioc (0:ℝ) y) :
    ratioC q (min y (xi q)) ≤ ratioC q a := by
  rcases eq_or_ne a (min y (xi q)) with h|h
  · rw [h]
  · exact (ratioC_unique hq hy ha h).le

end Planar
