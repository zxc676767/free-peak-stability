import LQSlack

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

theorem slope_int (S : Base n) (hF : LipschitzWith K F) (t : ℝ) :
    Integrable (slopeN F shrink 0 t) (μ S) := by
  apply cont_int
  change Continuous (fun x => slopeN F shrink 0 t x)
  simp only [slopeN,slope_def_module]
  exact (((hF.continuous.comp (shrink_c _)).sub
    (hF.continuous.comp (shrink_c _))).const_smul _).norm

theorem trace_step (hz : 0∈S.carrier) (ha : IsCompact A) (ca : Convex ℝ A)
    (hr : 0<ρ) (hB : closedBall (0:Space n) ρ ⊆ A)
    (hF : LipschitzWith K F) (hh : ∀ x∈S.carrier, infDist x A ≤ ‖F x-w‖)
    (ht : 0<t) (ht' : t≤1/2) :
    ρ*(1-∫ x, oneA A x ∂μ S) ≤ (∫ x, slopeN F shrink 0 t x ∂μ S) +
      2*2^n*((∫ x, ‖F x-w‖ ∂μ S)+t*ρ) := by
  let J := slack A F w ρ t
  have hi : Integrable J (μ S) := slack_int S ha hF.continuous w ρ t id continuous_id
  have hj : Integrable (fun x => J (shrink t x)) (μ S) :=
    slack_int S ha hF.continuous w ρ t _ (shrink_c t)
  have hj' := shrink_bound hz ht.le ht' hi (fun _ hx => slack_nn ht hr (hh _ hx))
  have hg : Integrable (fun x => ‖F x-w‖) (μ S) :=
    cont_int S (hF.continuous.sub continuous_const).norm
  have hu : (∫ x, J x ∂μ S) ≤ (∫ x, ‖F x-w‖ ∂μ S)+t*ρ := by

    refine (integral_mono hi (hg.add (integrable_const (t*ρ))) (fun _ => slack_le ht hr)).trans_eq ?_
    change (∫ x, ‖F x-w‖+t*ρ ∂μ S) = _
    rw [integral_add hg (integrable_const _)]
    simp
  have hp := slope_int S hF t
  have hs : Integrable (fun x => 1-oneA A x) (μ S) :=
    (integrable_const _).sub (cut_in ha.measurableSet)
  have he : (∫ x, t*ρ*(1-oneA A x) ∂μ S) ≤
      ∫ x, t*slopeN F shrink 0 t x+(J (shrink t x)-J x) ∂μ S :=
    integral_mono (hs.const_mul _) ((hp.const_mul _).add (hj.sub hi))
      (slack_step ha ca hr hB ht ht' F w)
  rw [integral_const_mul,integral_sub (integrable_const _) (cut_in ha.measurableSet),
    integral_add (hp.const_mul _) (show Integrable (fun x => J (shrink t x)-J x) (μ S) from hj.sub hi),integral_const_mul,integral_sub hj hi] at he
  have hc : (∫ _ : Space n, (1:ℝ) ∂μ S) = 1 := by simp
  rw [hc] at he
  unfold oneA
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hj',mul_le_mul_of_nonneg_left hu (by positivity : 0≤2*2^n*t)]

end Planar.LQ
