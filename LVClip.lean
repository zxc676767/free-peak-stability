import LVCut
import LQSlack

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

def clip (F : Space n → Space n) (D : ℝ) (u : Space n) (x : Space n) :=
  (min ‖F x‖ D)^2 • u

theorem clip_lip (hF : LipschitzWith K F) (hD : 0<D) (hu : ‖u‖=1) :
    ∃ L, LipschitzWith L (clip F D u) := by
  have h : LipschitzWith K (fun x => ‖F x‖) :=
    by simpa using lipschitzWith_one_norm.comp hF
  have hm := h.min_const D
  refine ⟨⟨(K:ℝ)*(2*D),by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,clip,clip,← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,
    sq_sub_sq,abs_mul]
  have h₁ := hm.dist_le_mul x y
  rw [Real.dist_eq] at h₁
  have h₂ : |min ‖F x‖ D + min ‖F y‖ D| ≤ 2*D := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [min_le_right ‖F x‖ D,min_le_right ‖F y‖ D]
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq
    (by simp only [NNReal.coe_mk];ring)

theorem clip_deriv {x : Space n} (hx : DifferentiableAt ℝ F x)
    (hd : ‖F x‖<D) (hu : ‖u‖=1) :
    ‖fderiv ℝ (clip F D u) x‖ ≤ 2*‖F x‖*‖fderiv ℝ F x‖ := by
  have h := hx.hasFDerivAt.norm_sq.smul_const u
  have he : clip F D u =ᶠ[𝓝 x] (fun y => ‖F y‖^2 • u) := by
    filter_upwards [hx.continuousAt.norm.eventually (gt_mem_nhds hd)] with y hy
    exact congrArg (fun t : ℝ => t^2 • u) (min_eq_left (le_of_lt hy))
  rw [(h.congr_of_eventuallyEq he).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,two_smul,norm_smul,
    hu,mul_one,Real.norm_eq_abs,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (F x) (fderiv ℝ F x v)).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ F x).le_opNorm v) (norm_nonneg _))) (by norm_num : (0:ℝ)≤2)

theorem clip_pair {x y : Space n} (hx : ‖F x‖ < D) (hy : ‖F y‖ < D) (hu : ‖u‖=1) :
    ‖F y‖^2 - 2*(‖F x‖*‖F y‖) ≤ ‖clip F D u y - clip F D u x‖ := by
  rw [clip,clip,min_eq_left hx.le,min_eq_left hy.le,← sub_smul,norm_smul,hu,
    mul_one,Real.norm_eq_abs]
  rcases le_total ‖F x‖ ‖F y‖ with h|h
  · linarith only [le_abs_self (‖F y‖^2-‖F x‖^2),mul_le_mul_of_nonneg_left h (norm_nonneg (F x)),
      sq_nonneg ‖F x‖]
  linarith only [abs_nonneg (‖F y‖^2-‖F x‖^2),mul_le_mul_of_nonneg_right h (norm_nonneg (F y)),
    sq_nonneg ‖F y‖]

end Planar.LV

