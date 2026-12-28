import OAModulus
import NPPair
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}
open KG LP
variable {e : E ≃L[ℝ] Space 2} {p q : E} {δ D W R : ℝ}

theorem span_bound {U : Set E} (h : KL.Body U)
    (hc : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ W) : spanSize U ≤ 2*W := by
  obtain ⟨y,hy,me⟩ := h.compact.exists_isMinOn h.nonempty continuous_fst.continuousOn
  obtain ⟨z,hz,mf⟩ := h.compact.exists_isMinOn h.nonempty continuous_snd.continuousOn
  have hl : left U=y.1 := IsLeast.csInf_eq ⟨⟨y,hy,rfl⟩,by
    rintro _ ⟨w,hw,rfl⟩; exact me hw⟩
  have hr : right U≤W+y.1 := by
    apply csSup_le (h.nonempty.image _)
    rintro _ ⟨w,hw,rfl⟩
    have hd := hc w hw y hy
    simp only [Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs,max_le_iff] at hd
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hd.1)
  have hu : roof U KL.up 0≤W+z.2 := by
    apply csSup_le (h.nonempty.image _)
    rintro _ ⟨w,hw,rfl⟩
    simp only [zero_mul,sub_zero]
    have hd := hc w hw z hz
    simp only [Prod.norm_def,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at hd
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hd.2)
  have hd : roof U KL.down 0≤ -z.2 := by
    apply csSup_le (h.nonempty.image _)
    rintro _ ⟨w,hw,rfl⟩
    simp only [zero_mul,sub_zero]
    exact neg_le_neg (mf hw)
  unfold spanSize
  linarith only [hl,hr,hu,hd]

theorem mid_span (e : E ≃L[ℝ] Space 2) (hA : PR.Solid A) (hB : PR.Solid B)
    (hr : JS.mix A B (1/2) ⊆ closedBall 0 R) :
    spanSize (e ⁻¹' B) ≤ 2*(‖e.symm.toContinuousLinearMap‖ * (4*R)) := by
  apply span_bound ((LH.body hB).pre e)
  intro x hx y hy
  obtain ⟨a,ha⟩ := hA.nonempty
  have m (u) (hu : u ∈ e ⁻¹' B) : ‖(1/2:ℝ) • a+(1/2:ℝ) • e u‖ ≤ R := by
    rw [JS.mix,show (1:ℝ)-1/2=1/2 by norm_num] at hr
    simpa using mem_closedBall.mp (hr
      (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set (show e u ∈ B from hu))))
  have hl : ‖e x-e y‖ ≤ 4*R := by
    have h := (norm_sub_le _ _).trans (add_le_add (m x hx) (m y hy))
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
    linarith
  have h := e.symm.toContinuousLinearMap.le_opNorm (e x-e y)
  simp only [ContinuousLinearEquiv.coe_coe,map_sub,e.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))

end Planar.OA
