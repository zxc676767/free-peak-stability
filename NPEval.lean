import NPNorm
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


variable {V : ℕ → Dir n → Space n} {W : Edge n}

theorem trace_L1 (hv : ∀ᶠ j in atTop, MemLp (V j) 2 (σ n))
    (ht : Tendsto (fun j => ∫ ω, ‖V j ω-W ω‖^2 ∂σ n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, ‖V j ω-W ω‖ ∂σ n) atTop (𝓝 0) := by
  have ht' := (ht.const_mul ((σ n).real univ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht'
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_ ht'
  filter_upwards [hv] with j hj
  have hd := hj.sub (Lp.memLp W)
  have hi : Integrable (fun ω => ‖V j ω-W ω‖) (σ n) := (hd.integrable (by norm_num)).norm
  have hs : Integrable (fun ω => ‖V j ω-W ω‖^2) (σ n) :=
    (memLp_two_iff_integrable_sq_norm hd.1).mp hd
  by_cases hu : (σ n).real univ=0
  · have he : σ n = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top _ _))
    simp [he]
  have hp : 0 < (σ n).real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu)
  have h := jensen hp hi (by simpa only [Real.norm_eq_abs,abs_norm] using hs)
  simp only [Real.norm_eq_abs,abs_norm,sq_abs] at h
  exact (Real.le_sqrt_of_sq_le h)

variable {J : LD.Profile (volume : Measure (Space n))}
  {P : ℕ → LD.Profile (volume : Measure (Space n))}

def err (J H : LD.Profile (volume : Measure (Space n))) (W : Edge n) (ω : Dir n) :=
  |LD.normal H ω (W ω) - LD.normal J ω (W ω)|

theorem conv_normal (h : LD.closeTo J P) (W : Edge n) :
    (∀ᶠ j in atTop, Integrable (err J (P j) W) (σ n)) ∧
    Tendsto (fun j => ∫ ω, err J (P j) W ω ∂σ n) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := LD.profile_bound J
  have hk : LD.closeTo J (fun _ => J) := by simp [LD.closeTo]
  let f := fun ω => 2*M*‖W ω‖
  have hf : Integrable f (σ n) := ((Lp.memLp W).integrable (by norm_num)).norm.const_mul _
  have he (j) : AEStronglyMeasurable (err J (P j) W) (σ n) := by
    have hm := (Lp.stronglyMeasurable W).measurable.aemeasurable (μ:=σ n)
    exact (continuous_abs.measurable.comp_aemeasurable
      ((eval_meas (norm_meas (P j)) hm).sub (eval_meas (norm_meas J) hm))).aestronglyMeasurable
  have hh : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, ‖err J (P j) W ω‖ ≤ f ω := by
    filter_upwards [hb _ h,hb _ hk] with j hj hu
    filter_upwards [hj,hu,LD.normal_ae J,LD.normal_ae (P j)] with ω h₁ h₂ h₃ h₄
    have hl (p : Dual n) (hp : ‖p‖ ≤ M) : |p (W ω)| ≤ M * ‖W ω‖ :=
      (p.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    rw [Real.norm_eq_abs,err,abs_abs]
    unfold f
    exact (abs_sub _ _).trans ((add_le_add (hl _ (h₁.2 _ h₄.1)) (hl _ (h₂.2 _ h₃.1))).trans_eq
      (by ring))
  refine ⟨hh.mono fun j hj => hf.mono' (he j) hj,?_⟩
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence f (Eventually.of_forall he) hh hf ?_
  filter_upwards [LD.normal_ae J,LD.close_radial h,ae_all_iff.mpr (fun j => LD.normal_ae (P j))]
    with ω hω hr hj
  have ht := LD.contact_tendsto h hr (fun j => (hj j).1) hω.2
  have hu := ((ContinuousLinearMap.apply ℝ ℝ (W ω)).continuous.tendsto _).comp ht
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,sub_self,abs_zero,err] using
    (hu.sub_const (LD.normal J ω (W ω))).abs

end Planar.NP
