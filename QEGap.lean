import QEBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


open QC

theorem continuous_limit (u v : ℝ) : Continuous (limit u v) := by
  unfold limit
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · intro a
    exact (QS.Phi_cont.comp (show Continuous (fun y => (a-v*(QL.latent y+1/3))/u)
      by unfold QL.latent; fun_prop)).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => norm_Phi _
  · exact integrable_const _
  exact Eventually.of_forall fun y => QS.Phi_cont.comp
    (show Continuous (fun t : ℝ => (t-v*(QL.latent y+1/3))/u) by fun_prop)

theorem gap (hu : u ∈ Ioo 0 1) (hv : 0 < v) : ∃ t, Phi t < limit u v t := by
  let t := (v/3+1)/(1-u)
  let F := fun y => Phi ((t-v*(QL.latent y+1/3))/u)
  have hc : Continuous F :=
    QS.Phi_cont.comp (show Continuous (fun y => (t-v*(QL.latent y+1/3))/u)
      by unfold QL.latent; fun_prop)
  have hi : Integrable F CX.noise := (integrable_const (1:ℝ)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun _ => norm_Phi _)
  have he : t*(1-u) = v/3+1 := div_mul_cancel₀ _ (sub_pos.mpr hu.2).ne'
  have hx : ∀ᵐ y ∂CX.noise, 0 < F y - Phi t := by
    filter_upwards [CX.noise_nonneg] with y hy
    apply sub_pos.mpr
    apply QS.Phi_inc
    rw [lt_div_iff₀ hu.1]
    have h : QL.latent y ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
    nlinarith only [he,mul_nonpos_of_nonneg_of_nonpos hv.le h]
  have hpos : 0 < ∫ y, F y - Phi t ∂CX.noise := by
    apply (integral_pos_iff_support_of_nonneg_ae (hx.mono fun _ h => h.le)
      (hi.sub (integrable_const _))).mpr
    have hfull : Function.support (fun y => F y - Phi t) =ᵐ[CX.noise] univ := by
      filter_upwards [hx] with y hy
      exact propext ⟨fun _ => mem_univ y,fun _ => hy.ne'⟩
    rw [measure_congr hfull,measure_univ]
    exact zero_lt_one
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hpos
  exact ⟨t,sub_pos.mp hpos⟩

end Planar.QE
