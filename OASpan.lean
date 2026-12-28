import OATest
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

theorem limits (h : KL.Body A) {x : E} (hx : x∈A) :
    left A ≤ x.1 ∧ x.1 ≤ right A ∧ -roof A KL.down 0 ≤ x.2 ∧ x.2 ≤ roof A KL.up 0 := by
  have h₁ := h.compact.image continuous_fst
  have hy (f : E →ₗ[ℝ] ℝ) : f x ≤ roof A f 0 := by
    have hc : Continuous (fun w : E => f w - 0*w.1) :=
      f.continuous_of_finiteDimensional.sub (continuous_const.mul continuous_fst)
    apply le_csSup (h.compact.image hc).bddAbove
    exact ⟨x,hx,by simp⟩
  exact ⟨csInf_le h₁.bddBelow ⟨x,hx,rfl⟩,le_csSup h₁.bddAbove ⟨x,hx,rfl⟩,
    neg_le.mp (show -x.2 ≤ roof A KL.down 0 from hy KL.down),hy KL.up⟩

theorem span_nn (h : KL.Body A) : 0 ≤ spanSize A := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨hl,hr,hd,hu⟩ := limits h hx
  unfold spanSize
  linarith

theorem inc (h : KL.Body A) (p q : E) :
    readout A p-readout A q ≤ ‖p-q‖*spanSize A := by
  obtain ⟨x,hx,ht,_⟩ := attain h p
  obtain ⟨y,_,ht',hm⟩ := attain h q
  obtain ⟨hl,hr,hd,hu⟩ := limits h hx
  have hl₁ : q.1-p.1 ≤ ‖p-q‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs]
    exact (neg_sub p.1 q.1 ▸ neg_le_abs (p.1-q.1) : q.1-p.1 ≤ |p.1-q.1|).trans (le_max_left _ _)
  have hl₂ : q.2-p.2 ≤ ‖p-q‖ := by
    rw [Prod.norm_def,Prod.snd_sub,Real.norm_eq_abs]
    exact (neg_sub p.2 q.2 ▸ neg_le_abs (p.2-q.2) : q.2-p.2 ≤ |p.2-q.2|).trans (le_max_right _ _)
  simp only [readout,anchor,spanSize,ht,ht']
  linarith only [hm x hx,mul_le_mul_of_nonneg_right hl₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right hl₂ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hl (norm_nonneg (p-q)),
    mul_le_mul_of_nonneg_left hd (norm_nonneg (p-q))]

theorem mod_bound (h : KL.Body A) (p q : E) :
    |readout A p-readout A q| ≤ ‖p-q‖*spanSize A := by
  have ht := inc h q p
  rw [norm_sub_rev] at ht
  exact abs_le.mpr ⟨by linarith,inc h p q⟩

@[simp] theorem at_zero (h : KL.Body A) : readout A 0=0 := by
  obtain ⟨x,_,ht,_⟩ := attain h 0
  simp [readout,ht]

theorem size {e : E ≃L[ℝ] Space 2} {P J : Set (Space 2)} {p : E}
    (hP : Reads e P p) (hJ : Reads e J 0) (hp : ‖p‖≤1) :
    spanSize (e ⁻¹' P) ≤ 2*spanSize (e ⁻¹' J) := by
  have hu := hJ.2 _ hP.1
  rw [at_zero (hP.1.pre e),zero_add,LH.symm,hP.2 _ hJ.1] at hu
  have ht := inc (hJ.1.pre e) p 0
  rw [at_zero (hJ.1.pre e),sub_zero,sub_zero] at ht
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hp (span_nn (hJ.1.pre e))]

end Planar.OA
