import Kernels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise derivative bounds in Proposition 8.2. -/
noncomputable section

namespace Planar
open Set

/-- The q = 0 endpoint used to interpolate the polynomial in q.
Only the polynomial is evaluated at zero, not a derivative of a negative moment. -/
theorem exponential_remainder {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x^2 + 2*x*Real.exp (-x) - 2*(1-Real.exp (-x)) := by
  let f := fun y : ℝ => y^2 + 2*y*Real.exp (-y) - 2*(1-Real.exp (-y))
  have hd (y : ℝ) : HasDerivAt f (2*y*(1-Real.exp (-y))) y := by
    have i := hasDerivAt_id' y
    have e := i.neg.exp
    convert ((i.pow 2).add ((i.const_mul (2:ℝ)).mul e)).sub
      ((e.const_sub 1).const_mul 2) using 1
    ring
  have hdiff : Differentiable ℝ f := fun y => (hd y).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro y hy
    have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
    have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0)
    rw [(hd y).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [show f 0 = 0 by simp [f]] at h
  exact h

theorem f_curvature_poly {a q : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) :
    let x := -Real.log a
    2*q*(1-a)^2 ≤
      x^2*(1-q)*(1+q*(1-a))+2*x*(a+2*q*(1-a))-2*(1-a) := by
  let x := -Real.log a
  have hx : 1-a ≤ x := by
    unfold x
    linarith only [Real.log_le_sub_one_of_pos ha]
  have hda : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hdq : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have hzero : 0 ≤ x^2 + 2*x*a - 2*(1-a) := by
    have he := exponential_remainder (hda.trans hx)
    rwa [show -x = Real.log a by unfold x; ring, Real.exp_log ha] at he
  have hone : 2*(1-a)^2 ≤ 2*x*(2-a) - 2*(1-a) := by
    linarith only [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 2-a)]
  change 2*q*(1-a)^2 ≤ x^2*(1-q)*(1+q*(1-a))+2*x*(a+2*q*(1-a))-2*(1-a)
  have slack : 0 ≤ q*(1-q)*x^2*(1-a) := by positivity
  linarith only [mul_nonneg hdq hzero, mul_le_mul_of_nonneg_left hone hq.le, slack]

variable {a q : ℝ}

theorem F1_bound (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    a^q*(1+q*(1-a)) ≤ - F1 q a := by
  unfold F1
  rw [neg_neg]
  rcases ha.1.eq_or_lt with h | h
  · subst a
    simp [Real.zero_rpow hq.ne']
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha.1 q)
  have hx : 1-a ≤ -Real.log a := by linarith only [Real.log_le_sub_one_of_pos h]
  have hda : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hdq : 0 ≤ 1-q := sub_nonneg.mpr hu
  have hlog : 0 ≤ -Real.log a := hda.trans hx
  have hs : 0 ≤ (-Real.log a)*(1-q)*q*(1-a) := by positivity
  linarith only [hs, mul_le_mul_of_nonneg_right hx hdq]

/-- A stronger quantitative estimate that implies both the nonnegative
and strict versions of the F second derivative bound. -/
theorem F2_quantitative (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    a^q*(2*q*(1-a)^2) ≤ F2 q a := by
  unfold F2
  rcases ha.1.eq_or_lt with h | h
  · subst a
    simp [Real.zero_rpow hq.ne']
  exact mul_le_mul_of_nonneg_left (f_curvature_poly h ha.2 hq hu) (Real.rpow_nonneg ha.1 q)

theorem F2_bound (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ F2 q a := by
  have ha' := ha.1
  exact le_trans (by positivity) (F2_quantitative hq hu ha)

theorem F2_strict (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < F2 q a := by
  have ha' := ha.1
  have ht := sub_pos.mpr ha.2
  exact lt_of_lt_of_le (by positivity)
    (F2_quantitative hq hu (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1.le, ha.2.le⟩))

theorem F2_vanish_iff (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    F2 q a = 0 ↔ a = 0 ∨ a = 1 := by
  rcases ha.1.eq_or_lt with h | h
  · subst a
    simp [F2, Real.zero_rpow hq.ne']
  rcases ha.2.eq_or_lt with h' | h'
  · subst a
    simp [F2]
  exact iff_of_false (F2_strict hq hu (show a ∈ Ioo (0:ℝ) 1 from ⟨h,h'⟩)).ne'
    (not_or.mpr ⟨h.ne',h'.ne⟩)

theorem G1_bound (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    ((2*q-1)/2)*a^(q+1) ≤ - G1 q a := by
  unfold G1
  rw [neg_neg]
  have hdq : 0 ≤ 1-q := sub_nonneg.mpr hu
  have hlog : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.1 ha.2)
  have hp := Real.rpow_nonneg ha.1 (q+1)
  have hs : 0 ≤ a^(q+1)*q*(1-q)*(-Real.log a) := by positivity
  linarith only [hs]

theorem G2_bound (hq : 0 < q) (hu : q ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
    - G2 q a ≤ a^(2*q) := by
  unfold G2
  rw [neg_neg]
  rcases ha.1.eq_or_lt with h | h
  · subst a
    simp [Real.zero_rpow (by positivity : q+1 ≠ 0), Real.zero_rpow (by positivity : 2*q ≠ 0)]
  have hdq : 0 ≤ 1-q := sub_nonneg.mpr hu
  have hlog : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.1 ha.2)
  have hpow : a^(2*q) = a^(q+1)*Real.exp ((1-q)*(-Real.log a)) := by
    rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos h, ← Real.exp_add]
    congr 1
    ring
  rw [hpow]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha.1 _)
  have hs : 0 ≤ q*(1-q)*(-Real.log a)^2 := by positivity
  linarith only [hs, mul_nonneg hq.le hlog, Real.add_one_le_exp ((1-q)*(-Real.log a))]

end Planar
