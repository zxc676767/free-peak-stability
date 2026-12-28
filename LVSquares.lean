import LVClip

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

theorem pair_int (S : Base n) (hF : Continuous F) :
    Integrable (fun p => ‖F p.2-F p.1‖) (π₂ S) := by
  obtain ⟨L,hL⟩ := S.cp.exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const (L+L)).mono'
    (((hF.comp continuous_snd).sub (hF.comp continuous_fst)).norm.aestronglyMeasurable) ?_
  filter_upwards [on_pair S] with p hp
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (hL _ hp.2) (hL _ hp.1))

theorem pair_sq (hF : LipschitzWith K F)
    (hd : ∀ x∈S.carrier, ‖F x‖ < D) (hu : ‖u‖=1) :
    (∫ x, ‖F x‖^2 ∂μ S) - 2*(∫ x, ‖F x‖ ∂μ S)^2 ≤
      ∫ p, ‖clip F D u p.2-clip F D u p.1‖ ∂π₂ S := by
  have hi := LQ.cont_int S (hF.continuous.norm.pow 2)
  have hj := LQ.cont_int S hF.continuous.norm
  have hf : Integrable (fun p => ‖F p.2‖^2) (π₂ S) := by
    simpa using (integrable_const (μ:=μ S) (1:ℝ)).mul_prod hi
  have hg := (hj.mul_prod hj).const_mul (2:ℝ)
  have hc : Continuous (clip F D u) :=
    ((hF.continuous.norm.min continuous_const).pow 2).smul continuous_const
  have h := integral_mono_ae (hf.sub hg) (pair_int S hc) (by
    filter_upwards [on_pair S] with p hp
    exact clip_pair (hd _ hp.1) (hd _ hp.2) hu)
  have hup : (∫ p, ‖F p.1‖*‖F p.2‖ ∂π₂ S) =
      (∫ x, ‖F x‖ ∂μ S)*(∫ x, ‖F x‖ ∂μ S) :=
    integral_prod_mul (fun x => ‖F x‖) (fun x => ‖F x‖)
  rw [integral_sub' hf hg,integral_const_mul,hup] at h
  have he : (∫ p, ‖F p.2‖^2 ∂π₂ S) = ∫ x, ‖F x‖^2 ∂μ S := by
    rw [integral_prod _ hf]
    simp [Measure.real]
  rw [he,← sq] at h
  exact h

theorem sqgrad_int (hF : LipschitzWith K F) {ν : Measure (Space n)} [IsFiniteMeasure ν] :
    Integrable (fun x => ‖fderiv ℝ F x‖^2) ν := by
  refine (integrable_const ((K:ℝ)^2)).mono'
    (((measurable_fderiv ℝ F).norm).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hF) _

theorem grad_pair_sq (hF : LipschitzWith K F) (hp : 0≤P)
    (hd : ∀ x∈S.carrier, ‖F x‖ < D) (hu : ‖u‖=1) :
    P*(∫ x, ‖fderiv ℝ (clip F D u) x‖ ∂μ S) ≤
      (∫ x, ‖F x‖^2 ∂μ S)/2 + 2*P^2*(∫ x, ‖fderiv ℝ F x‖^2 ∂μ S) := by
  have hi := (LQ.cont_int S (hF.continuous.norm.pow 2)).div_const (2:ℝ)
  have hj := (sqgrad_int (ν:=μ S) hF).const_mul (2*P^2)
  rw [← integral_const_mul,← integral_div,← integral_const_mul,← integral_add hi hj]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg hp (norm_nonneg _)) (hi.add hj) ?_
  have hdif : ∀ᵐ x ∂μ S, DifferentiableAt ℝ F x :=
    Measure.ae_smul_measure (ae_restrict_of_ae (hF.ae_differentiableAt (μ:=volume))) _
  filter_upwards [on_base S,hdif] with x hx hy
  refine (mul_le_mul_of_nonneg_left (clip_deriv hy (hd _ hx) hu) hp).trans ?_
  change _ ≤ ‖F x‖^2/2 + 2*P^2*‖fderiv ℝ F x‖^2
  linarith only [sq_nonneg (‖F x‖-2*P*‖fderiv ℝ F x‖)]

theorem poincare_sq (hR : 0<R) (hc : S.carrier ⊆ closedBall 0 R)
    (hF : LipschitzWith K F) (hu : ‖u‖=1) :
    (∫ x, ‖F x‖^2 ∂μ S) ≤ 4*(∫ x, ‖F x‖ ∂μ S)^2 +
      4*(2*R*2^n)^2*(∫ x, ‖fderiv ℝ F x‖^2 ∂μ S) := by
  obtain ⟨M,hM⟩ := S.cp.exists_bound_of_continuousOn hF.continuous.continuousOn
  let D := |M|+1
  have hd (x) (hx : x ∈ S.carrier) : ‖F x‖<D :=
    (hM x hx).trans_lt ((le_abs_self M).trans_lt (lt_add_one _))
  obtain ⟨L,hL⟩ := clip_lip hF (show 0<D by unfold D;positivity) hu
  have h₁ := (pair_sq hF hd hu).trans (LQ.pair_bound hR hc hL)
  rw [← mul_assoc (2*R)] at h₁
  have h₂ := h₁.trans (grad_pair_sq hF (by positivity) hd hu)
  linarith only [h₂]

end Planar.LV

