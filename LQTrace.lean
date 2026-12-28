import LQStep

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

theorem radial_limit (hR : S.carrier ⊆ closedBall 0 R) (hF : LipschitzWith K F) :
    ∃ b ≤ R * (∫ x, ‖fderiv ℝ F x‖ ∂μ S),
      Tendsto (fun t => ∫ x, slopeN F shrink 0 t x ∂μ S) (𝓝[>] 0) (𝓝 b) := by
  let V := fun x : Space n => -x
  have hv : ∀ᵐ x ∂μ S, ‖V x‖≤R := by
    filter_upwards [on_base S] with x hx
    simpa only [V,norm_neg,dist_zero_right] using mem_closedBall.mp (hR hx)
  have hd : ∀ᵐ x ∂μ S, DifferentiableAt ℝ F (shrink 0 x) := by
    simpa only [shrink,sub_zero,one_smul,μ] using
      (Measure.ae_smul_measure (ae_restrict_of_ae (s:=S.carrier)
        (hF.ae_differentiableAt (μ:=volume))) (volume S.carrier)⁻¹)
  have hy (t : ℝ) (x : Space n) : shrink t x-shrink 0 x=(t-0) • V x := by
    simp only [shrink,V,smul_neg,sub_zero,sub_smul,one_smul]
    abel
  refine ⟨_,?_,slopeN_limit hF (fun z => (shrink_c z).measurable) hy hv hd⟩
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((grad_int hF).const_mul R) ?_
  filter_upwards [hv] with x hx
  rw [show shrink 0 x=x by simp [shrink],mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem trace (hz : 0∈S.carrier) (hR : S.carrier ⊆ closedBall 0 R)
    (ha : IsCompact A) (ca : Convex ℝ A)
    (hr : 0<ρ) (hB : closedBall (0:Space n) ρ ⊆ A)
    (hF : LipschitzWith K F) (hh : ∀ x∈S.carrier, infDist x A ≤ ‖F x-w‖) :
    ρ*volume.real (S.carrier \ A) ≤ R*(∫ x in S.carrier, ‖fderiv ℝ F x‖) +
      2*2^n*(∫ x in S.carrier, ‖F x-w‖) := by
  obtain ⟨b,hb,ht⟩ := radial_limit hR hF
  have hm := ht.add ((((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
    from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ρ).const_add
    (∫ x, ‖F x-w‖ ∂μ S)).const_mul (2*2^n))
  rw [zero_mul,add_zero] at hm
  have hq : ρ*(1-∫ x, oneA A x ∂μ S) ≤ b+2*2^n*(∫ x, ‖F x-w‖ ∂μ S) := by
    refine ge_of_tendsto hm ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t h₁ h₂
    exact trace_step hz ha ca hr hB hF hh h₁ (show t<1/2 from h₂).le
  have h := mul_le_mul_of_nonneg_left
    (hq.trans (add_le_add hb (le_refl (2*2^n*(∫ x, ‖F x-w‖ ∂μ S))))) S.pos.le
  rw [← outside_mass S ha.measurableSet,← normalized S (fun x => ‖fderiv ℝ F x‖),
    ← normalized S (fun x => ‖F x-w‖)]
  unfold oneA at h
  linarith only [h]

end Planar.LQ
