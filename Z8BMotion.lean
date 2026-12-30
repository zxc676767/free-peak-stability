import Z8BParameters
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem negative (ha : 0 < a) (hb : a ≤ 1/4) :
    oddPart a * vv a - 3*evenPart a*atom a*mv a < 0 := by
  have he : evenPart a + a^2 = 2*mv a + oddPart a := by
    rw [evenPart,mv,atom,oddPart]
    ring
  have hx := odd_log ha.le
  rw [he] at hx
  have ho := odd_pos ha
  have hp := even_pos ha
  have hnum : 2*(4+a^2) < 3*(3-a) := by nlinarith [mul_le_mul_of_nonneg_left hb ha.le]
  have ht : oddPart a * oddPart a < 3*evenPart a*mv a := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [mul_le_mul_of_nonneg_left hx hp.le,
      mul_le_mul_of_nonneg_right (even_log ha.le) ho.le,
      mul_lt_mul_of_pos_right hnum (mul_pos hp ho)]
  rw [vv_exp]
  linarith only [mul_lt_mul_of_pos_left ht (atom_pos a)]

theorem velocityD (ha : 0 < a) (hb : a ≤ 1/4) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt velocity d a := by
  have hv := vv_pos ha
  have hs := Real.sqrt_pos.mpr hv
  refine ⟨_,?_,(evenD a).div (((vvD a).sqrt hv.ne').pow 3) (pow_ne_zero 3 hs.ne')⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (pow_pos hs 3))
  have he : oddPart a * Real.sqrt (vv a)^3 -
      evenPart a * ((3:ℕ) * Real.sqrt (vv a)^((3:ℕ)-1) *
      (2*atom a*mv a/(2*Real.sqrt (vv a)))) =
      Real.sqrt (vv a) * (oddPart a * vv a - 3*evenPart a*atom a*mv a) := by
    norm_num
    have hf := Real.sq_sqrt hv.le
    generalize Real.sqrt (vv a) = s at hs hf ⊢
    rw [← hf]
    field_simp
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg hs (negative ha hb)

theorem testD (ha : 0 < a) (hb : a ≤ 1/4) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt test d a := by
  obtain ⟨d,hd,he⟩ := velocityD ha hb
  refine ⟨_,?_,he.mul ((G_deriv (z a)).comp a (zD ha))⟩
  have hp := velocity_pos ha
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hd (G_pos _))
    (mul_nonpos_of_nonneg_of_nonpos hp.le
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (z_nn _)) (G_pos _).le)
        (mul_pos (atom_pos _) hp).le))

theorem test_strict : StrictAntiOn test (Ioo 0 (1/4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    obtain ⟨d,_,hd⟩ := testD hx.1 hx.2.le
    exact hd.continuousAt.continuousWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  obtain ⟨d,h,hd⟩ := testD hx.1 hx.2.le
  exact hd.deriv.symm ▸ h

theorem scoreD (ha : 0 < a) : HasDerivAt score (atom a*(test a/K-1)) a := by
  rw [show score = fun x => atom x-Phi (-(z x)) from funext score_eq]
  convert (atomD a).sub ((((H_deriv (-(z a))).comp a (zD ha).neg)).div_const K) using 1
  rw [G_neg,test]
  ring

end Planar.Z8B
