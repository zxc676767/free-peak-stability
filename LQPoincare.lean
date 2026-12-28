import LQMove
import LJOscillation

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

theorem pair_bound (hR : 0<R) (hc : S.carrier ⊆ closedBall 0 R)
    (hF : LipschitzWith K F) :
    (∫ p, ‖F p.2-F p.1‖ ∂π₂ S) ≤ 2*R*(2^n * ∫ x, ‖fderiv ℝ F x‖ ∂μ S) := by
  have hV : ∀ᵐ p ∂π₂ S, ‖p.2-p.1‖≤2*R := by
    filter_upwards [on_pair S] with p hp
    have h₁ := mem_closedBall.mp (hc hp.1)
    have h₂ := mem_closedBall.mp (hc hp.2)
    rw [dist_zero_right] at h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  have hy (z t : ℝ) (p : Space n × Space n) :
      blend z p - blend t p = (z-t) • (p.2-p.1) := by
    simp only [blend,smul_sub,sub_smul,one_smul]
    abel
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ∀ᵐ p ∂π₂ S, DifferentiableAt ℝ F (blend t p) := by
    apply ae_of_ae_map (blend_measurable _).aemeasurable
    apply Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
      (Measure.absolutelyContinuous_of_le (map_bound (S:=S) ht)))
    exact Measure.ae_smul_measure
      (Measure.ae_smul_measure (ae_restrict_of_ae (hF.ae_differentiableAt (μ:=volume))) _) _
  have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∫ p, ‖fderiv ℝ F (blend t p)‖ ∂π₂ S) ≤
        2^n * ∫ x, ‖fderiv ℝ F x‖ ∂μ S :=
    avg_le_two (grad_int hF) (fun _ _ => norm_nonneg _) ht
  simpa [blend] using movement hF (by positivity : 0≤2*R)
    (fun z => blend_measurable z) hy hV hd hb

theorem poincare (hR : 0<R) (hc : S.carrier ⊆ closedBall 0 R)
    (hF : LipschitzWith K F) :
    ∃ w : Space n, (∫ x in S.carrier, ‖F x-w‖) ≤
      (2*R*2^n) * ∫ x in S.carrier, ‖fderiv ℝ F x‖ := by
  obtain ⟨L,hL⟩ := S.cp.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hj : Integrable (fun p => ‖F p.2 - F p.1‖) (π₂ S) := by
    refine (integrable_const (L+L)).mono'
      (((hF.continuous.comp continuous_snd).sub (hF.continuous.comp continuous_fst)).norm.aestronglyMeasurable) ?_
    filter_upwards [on_pair S] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hL _ hp.2) (hL _ hp.1))
  have h := pair_bound hR hc hF
  rw [integral_prod _ hj] at h
  obtain ⟨x,_,hx⟩ := exists_not_mem_null_le_integral hj.integral_prod_left (on_base S)
  refine ⟨F x,?_⟩
  have hu := mul_le_mul_of_nonneg_left (hx.trans h) S.pos.le
  rw [← normalized S,← normalized S (fun x => ‖fderiv ℝ F x‖)]
  exact hu.trans_eq (by dsimp only;ring)

end Planar.LQ
