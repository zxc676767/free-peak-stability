import OAResult
import LHContinuity
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

theorem disk_bound (p : Dual 2) : ‖p‖ ≤ supVal LH.disk p := by
  obtain ⟨x,_,hx,hm⟩ := LH.disk_body.compact.exists_sSup_image_eq_and_ge
    LH.disk_body.nonempty p.continuous.continuousOn
  rw [supVal,hx]
  have hn := hm 0 (by simp [LH.disk])
  rw [map_zero] at hn
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hn
  intro v hv
  have hl := hm (-v) (by simp [LH.disk,hv])
  rw [map_neg] at hl
  exact abs_le'.mpr ⟨hm _ (by simp [LH.disk,hv]),hl⟩

theorem sup_smul (ha : PR.Solid A) (p : Dual 2) (hr : 0<R) :
    supVal A (R • p) = R*supVal A p := by
  obtain ⟨x,hx,he,hm⟩ := sup_bound ha p
  obtain ⟨y,hy,hf,hn⟩ := sup_bound ha (R • p)
  rw [he,hf]
  exact le_antisymm (mul_le_mul_of_nonneg_left (hm _ hy) hr.le) (hn _ hx)

theorem pair_smul (ha : PR.Solid A) (hb : PR.Solid B) (p : Dual 2) (hr : 0<R) :
    pairChange A B w δ (R • p) = R*pairChange A B w δ p := by
  rw [pairChange,pairChange,sup_smul ha p hr,sup_smul hb p hr,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem global_bound (ha : PR.Solid A) (hb : PR.Solid B) (hr : 0<R)
    (hu : ∀ a∈closedBall (0:Dual 2) 1, |pairChange A B w δ a|≤R) (p : Dual 2) :
    |pairChange A B w δ p| ≤ R*supVal LH.disk p := by
  have hn := disk_bound p
  by_cases h : p=0
  · have hl := pair_smul (w:=w) (δ:=δ) ha hb p (show (0:ℝ)<2 by norm_num)
    rw [h,show pairChange A B w δ 0=0 by rw [h,smul_zero] at hl;linarith,abs_zero]
    exact mul_nonneg hr.le ((norm_nonneg _).trans (disk_bound _))
  have hp := norm_pos_iff.mpr h
  have hl := hu (‖p‖⁻¹ • p) (by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_smul_le (‖p‖⁻¹:ℝ) p).trans (by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']))
  rw [pair_smul ha hb p (inv_pos.mpr hp),abs_mul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp] at hl
  exact hl.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hn hr.le))

end Planar.OC
