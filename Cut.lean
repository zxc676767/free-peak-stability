import Shared
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 8.4: evaluation of both moments at the optimal cutoff -/

open MeasureTheory Set

noncomputable section
namespace Planar

theorem xi_mem {q : ℝ} (hq : 0 < q) : xi q ∈ Ioo (0 : ℝ) 1 := by
  unfold xi
  split_ifs with h
  · exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  refine ⟨Real.rpow_pos_of_pos hq _, ?_⟩
  rcases lt_or_gt_of_ne h with hl | hg
  · exact Real.rpow_lt_one hq.le hl (one_div_pos.mpr (sub_pos.mpr hl))
  · exact Real.rpow_lt_one_of_one_lt_of_neg hg
      (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hg))

theorem xi_exponent {q : ℝ} (hq : 0 < q) : xi q ^ (q - 1) = 1 / q := by
  by_cases h : q = 1
  · subst q
    simp
  rw [xi, if_neg h, ← Real.rpow_mul hq.le]
  have he : 1 / (1 - q) * (q - 1) = -1 := by
    have hn : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp
  rw [he, Real.rpow_neg_one, one_div]

theorem xi_power {q : ℝ} (hq : 0 < q) : xi q ^ q = xi q / q := by
  have hx := (xi_mem hq).1
  have h := xi_exponent hq
  rw [Real.rpow_sub_one hx.ne'] at h
  rw [(div_eq_iff hx.ne').mp h]
  ring

/-- The reciprocal kernel at the endpoint exponent is integrated separately. -/
theorem cutoff_integral {q : ℝ} (hq : 0 < q) :
    (∫ t in xi q..(1 : ℝ), t ^ (q - 2)) = 1 / q := by
  have hx := (xi_mem hq).1
  by_cases h : q = 1
  · subst q
    rw [show (1 : ℝ) - 2 = -1 by norm_num]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos hx zero_lt_one, Real.log_div one_ne_zero hx.ne',
      Real.log_one, xi, if_pos rfl, Real.log_exp]
    norm_num
  · have ht : q - 2 ≠ -1 := by intro e; apply h; linarith
    rw [integral_rpow (Or.inr ⟨ht, not_mem_uIcc_of_lt hx zero_lt_one⟩),
      show q - 2 + 1 = q - 1 by ring, Real.one_rpow, xi_exponent hq]
    have hn := sub_ne_zero.mpr h
    field_simp
    ring

/-- Restriction to the active interval avoids any integrability hypothesis
on the power with exponent [r - 1] at the origin. -/
private theorem hinge_integral {x : ℝ} (hx : 0 < x) (hx' : x < 1) (m r : ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, (m * t ^ r) * hinge x t) =
      m * ((∫ t in x..(1 : ℝ), t ^ r) - x * (∫ t in x..(1 : ℝ), t ^ (r - 1))) := by
  have hx0 : (0 : ℝ) ∉ Set.uIcc x 1 := not_mem_uIcc_of_lt hx zero_lt_one
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ r) volume x 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hx0)
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (r - 1)) volume x 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hx0)
  let f := fun t : ℝ => m * (t ^ r - x * t ^ (r - 1))
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, (Ioo x 1).indicator f t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change 0 < t ∧ t < 1 at ht
      by_cases c : x < t
      · rw [Set.indicator_of_mem (show t ∈ Ioo x 1 from ⟨c, ht.2⟩)]
        dsimp [hinge, f]
        rw [max_eq_left (sub_nonneg.mpr ((div_le_one ht.1).mpr c.le)),
          Real.rpow_sub_one ht.1.ne']
        ring
      · rw [Set.indicator_of_not_mem (show t ∉ Ioo x 1 from fun h => c h.1)]
        dsimp [hinge]
        rw [max_eq_right (sub_nonpos.mpr ((one_le_div ht.1).mpr (le_of_not_gt c))),
          mul_zero]
    _ = ∫ t in x..(1 : ℝ), f t := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr
          (show Ioo x (1 : ℝ) ⊆ Ioo 0 1 from fun _ ht => ⟨hx.trans ht.1, ht.2⟩),
        intervalIntegral.integral_of_le hx'.le, integral_Ioc_eq_integral_Ioo]
    _ = _ := by
      dsimp [f]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 (h2.const_mul _),
        intervalIntegral.integral_const_mul]

theorem rho_hinge {q : ℝ} (hq : 0 < q) :
    rho q (hinge (xi q)) = 1 - xi q * (q + 1) / q := by
  obtain ⟨hx, hx'⟩ := xi_mem hq
  rw [rho, hinge_integral hx hx', show q - 1 - 1 = q - 2 by ring, cutoff_integral hq,
    integral_rpow (Or.inl (by linarith : -1 < q - 1)), sub_add_cancel, Real.one_rpow,
    xi_power hq]
  field_simp
  ring

theorem pi_hinge {q : ℝ} (hq : 0 < q) :
    piM q (hinge (xi q)) = rho q (hinge (xi q)) + (xi q / q)^2 := by
  obtain ⟨hx, hx'⟩ := xi_mem hq
  rw [piM, hinge_integral hx hx', integral_rpow (Or.inl (by linarith : -1 < q)),
    integral_rpow (Or.inl (by linarith : -1 < q - 1)), sub_add_cancel, Real.one_rpow,
    Real.one_rpow, Real.rpow_add_one hx.ne', xi_power hq, rho_hinge hq]
  have hn : q + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem rho_one {q : ℝ} (hq : 0 < q) : rho q (fun _ => 1) = 1 := by
  rw [rho, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_one]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < q - 1)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hq.ne']
  field_simp

theorem piM_one {q : ℝ} (hq : 0 < q) : piM q (fun _ => 1) = 1 := by
  have hp : 0 < q + 1 := by linarith
  simpa only [rho, piM, add_sub_cancel_right] using rho_one hp


/-- Strict separation from the coefficient that follows by the elementary
pointwise argument, including the limiting exponent one. -/
theorem sharpC_gt {q : ℝ} (hq : 0 < q) : (1 + q)^2 < sharpC q := by
  have hx := (xi_mem hq).1
  have hq1 : 0 < 1 + q := by linarith
  have hl : Real.log (1 + q) < Real.log (q / xi q) := by
    rw [Real.log_div hq.ne' hx.ne']
    rcases lt_trichotomy q 1 with h | h | h
    · have hlog := Real.log_lt_sub_one_of_pos hq1 (by linarith)
      have hsub := Real.log_le_sub_one_of_pos hq
      have hden : 0 < 1 - q := sub_pos.mpr h
      rw [xi, if_neg h.ne, Real.log_rpow hq]
      calc
        _ < q := by linarith
        _ ≤ -q * Real.log q / (1 - q) := by
          rw [le_div_iff₀ hden]
          nlinarith [mul_le_mul_of_nonneg_left hsub hq.le]
        _ = _ := by field_simp; ring
    · subst q
      rw [xi, if_pos rfl, Real.log_exp, Real.log_one]
      linarith [Real.log_lt_sub_one_of_pos hq1 (by norm_num)]
    · have hden := sub_pos.mpr h
      have hsub := Real.one_sub_inv_le_log_of_pos hq
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hq1 hq)
        (by rw [Ne, div_eq_iff hq.ne']; linarith)
      rw [Real.log_div hq1.ne' hq.ne'] at hlog
      rw [xi, if_neg h.ne', Real.log_rpow hq]
      have haux : q⁻¹ ≤ Real.log q / (q - 1) := by
        rw [le_div_iff₀ hden, mul_sub, inv_mul_cancel₀ hq.ne', mul_one]
        exact hsub
      have haux' : (1 + q) / q - 1 = q⁻¹ := by field_simp
      have haux'' : 1 / (1 - q) * Real.log q = -(Real.log q / (q - 1)) := by
        rw [show 1 - q = -(q - 1) by ring, div_neg, neg_mul, one_div, inv_mul_eq_div]
      linarith
  have hlt := (Real.log_lt_log_iff hq1 (div_pos hq hx)).mp hl
  unfold sharpC
  nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]


/-- Distinct positive exponents have distinct interior knots. -/
theorem xi_strictMono : StrictMonoOn xi (Ioi (0 : ℝ)) := by
  intro q hq r hr hqr
  change 0 < q at hq
  change 0 < r at hr
  apply (Real.log_lt_log_iff (xi_mem hq).1 (xi_mem hr).1).mp
  by_cases h : q = 1
  · subst q
    rw [xi, if_pos rfl, Real.log_exp, xi, if_neg hqr.ne', Real.log_rpow hr,
      one_div, inv_mul_eq_div]
    rw [lt_div_iff_of_neg (sub_neg.mpr hqr)]
    linarith [Real.log_lt_sub_one_of_pos hr hqr.ne']
  by_cases h' : r = 1
  · subst r
    rw [xi, if_neg h, Real.log_rpow hq, xi, if_pos rfl, Real.log_exp, one_div,
      inv_mul_eq_div, div_lt_iff₀ (sub_pos.mpr hqr)]
    linarith [Real.log_lt_sub_one_of_pos hq h]
  have hs := strictConcaveOn_log_Ioi.secant_strict_mono (zero_lt_one' ℝ) hq hr h h' hqr
  rw [Real.log_one, sub_zero, sub_zero] at hs
  rw [xi, if_neg h, Real.log_rpow hq, xi, if_neg h', Real.log_rpow hr,
    show 1 - q = -(q-1) by ring, show 1 - r = -(r-1) by ring]
  simpa only [one_div, inv_neg, neg_mul, inv_mul_eq_div, neg_lt_neg_iff] using hs

theorem hinge_knot_lt {q r c d : ℝ} (hq : 0 < q) (hqr : q < r) (hc : 0 < c) :
    c * hinge (xi q) (xi r) > d * hinge (xi r) (xi r) := by
  have hr := hq.trans hqr
  have hxr := (xi_mem hr).1
  have hk := xi_strictMono (show q ∈ Ioi (0:ℝ) from hq) hr hqr
  rw [hinge, hinge, div_self hxr.ne', sub_self, max_self, mul_zero]
  exact mul_pos hc (lt_of_lt_of_le (sub_pos.mpr ((div_lt_one hxr).mpr hk)) (le_max_left _ _))

end Planar
