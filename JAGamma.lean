import JANat
import JHLaw
import QECond
import QEGamma
import QEMoment

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem law_cube (hn : 0 < n) :
    law (n:ℝ) = (Center.cube n).map (Center.W n 0) := by
  rw [←JH.S_cube,JH.S_gammaSucc hn]
  cases n
  · omega
  · rw [Nat.cast_succ,law_succ,Nat.add_sub_cancel]

theorem nat_error (hn : 0 < n) (t : ℝ) :
    |(center n).real (Iic (Real.sqrt (n:ℝ)*t)) - QC.Phi t| ≤
      QG.constant / Real.sqrt (n:ℝ) := by
  rw [center,law_cube hn,Measure.map_map (by fun_prop) (Center.W_measurable _ _),
    map_measureReal_apply (show Measurable ((fun x : ℝ => x-(n:ℝ)) ∘ Center.W n 0) from (measurable_id.sub measurable_const).comp (Center.W_measurable n 0)) measurableSet_Iic]
  exact QG.gamma_error hn t

theorem cond_bound (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 1) (t x : ℝ) :
    |(center n).real (Iic (Real.sqrt (a+n)*t-x)) - QC.Phi t| ≤
      QG.constant/Real.sqrt (n:ℝ) + (|t|+|x|)/Real.sqrt (n:ℝ)/TG.K := by
  have hd : |Real.sqrt (a+n)-Real.sqrt n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_left ha.1)))]
    rw [sub_le_iff_le_add]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),ha.2,Real.sqrt_nonneg (n:ℝ)]
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  let s := (Real.sqrt (a+n)*t-x)/Real.sqrt (n:ℝ)
  have h := nat_error hn s
  rw [show Real.sqrt (n:ℝ) * s = Real.sqrt (a+n)*t-x from mul_div_cancel₀ _ hp.ne'] at h
  apply (abs_sub_le _ (QC.Phi s) _).trans
  apply add_le_add h
  apply (QE.phi_abs _ _).trans
  apply div_le_div_of_nonneg_right _ TG.K_pos.le
  rw [show s-t = ((Real.sqrt (a+n)-Real.sqrt (n:ℝ))*t - x)/Real.sqrt (n:ℝ)
      by unfold s;field_simp;ring,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hd

end Planar.JA
