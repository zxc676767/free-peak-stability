import FSGBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSG
open BP
variable {s l m a b c u v t y : ℝ}

variable {h z : ℝ}

/-- Rescaled logarithm with the same formula on both sides of the
log-concave case, after reflecting the square root parameter at one. -/
def A (h z : ℝ) := 1 + (Real.exp (h*z)-1)/h^2
def H (h z : ℝ) := (h*z - h^2*Real.log (A h z))/(1-h^2)

theorem exp_lb (hh : 0 < h) (hz : 0 ≤ z) : 0 ≤ Real.exp (h*z)-1 := by
  simpa only [Real.exp_zero,sub_nonneg] using Real.exp_le_exp.mpr (mul_nonneg hh.le hz)

theorem A_pos (hh : 0 < h) (hz : 0 ≤ z) : 0 < A h z :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (exp_lb hh hz) (sq_nonneg _))

theorem H_deriv (hh : 0 < h) (hh₁ : h < 1) (hz : 0 ≤ z) :
    HasDerivAt (H h) (h*(Real.exp (h*z)-1)/(h^2+(Real.exp (h*z)-1))) z := by
  have he : HasDerivAt (fun z => h*z) h z := by simpa using (hasDerivAt_id' z).const_mul h
  have ha : HasDerivAt (A h) (Real.exp (h*z) * h / h^2) z :=
    ((he.exp.sub_const 1).div_const _).const_add 1
  have hq : 0 < 1-h^2 := by nlinarith
  have hp : 0 < h^2+(Real.exp (h*z)-1) :=
    add_pos_of_pos_of_nonneg (by positivity) (exp_lb hh hz)
  have ha' := A_pos hh hz
  convert (he.sub ((ha.log ha'.ne').const_mul (h^2))).div_const (1-h^2) using 1
  field_simp
  unfold A
  field_simp
  ring

theorem H_deriv_le (hh : 0 < h) (hh₁ : h < 1) (hz : 0 ≤ z) :
    h*(Real.exp (h*z)-1)/(h^2+(Real.exp (h*z)-1)) ≤ 1-Real.exp (-z) := by
  have he := convexOn_exp.2 (mem_univ z) (mem_univ 0) hh.le (sub_nonneg.mpr hh₁.le)
    (by ring : h + (1-h)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero] at he
  have he' : 0 ≤ h*(Real.exp z - 1)-(Real.exp (h*z)-1) := by linarith only [he]
  have hl : 0 ≤ Real.exp z-1 := by
    simpa only [Real.exp_zero,sub_nonneg] using Real.exp_le_exp.mpr hz
  have hp : 0 < h^2+(Real.exp (h*z)-1) :=
    add_pos_of_pos_of_nonneg (by positivity) (exp_lb hh hz)
  rw [Real.exp_neg]
  have hez := Real.exp_pos z
  field_simp
  rw [div_le_div_iff₀ hp hez]
  linarith only [mul_nonneg hh.le he',
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hh₁.le) hl) (exp_lb hh hz)]

theorem H_le (hh : 0 < h) (hh₁ : h < 1) (hz : 0 ≤ z) :
    H h z ≤ z-1 + Real.exp (-z) := by
  let f (x : ℝ) := x-1 + Real.exp (-x) - H h x
  have hf (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt f (1 + Real.exp (-x)*(-1) -
        h*(Real.exp (h*x)-1)/(h^2+(Real.exp (h*x)-1))) x :=
    (((hasDerivAt_id' x).sub_const 1).add (hasDerivAt_id' x).neg.exp).sub (H_deriv hh hh₁ hx)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    linarith only [H_deriv_le hh hh₁ (show 0 ≤ x from interior_subset hx)]
  have h0 : f 0 = 0 := by simp [f,H,A]
  have hle := hmono (left_mem_Ici) hz hz
  rw [h0] at hle
  exact sub_nonneg.mp hle

end Planar.FSG
