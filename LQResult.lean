import LQPoincare
import LQTrace

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

def coeff (n : ℕ) (r R : ℝ) := max
  ((R+2*2^n*(2*R*2^n))/(r/4)) (2*(2*R*2^n)/cutoff n r)

theorem coeff_pos (n : ℕ) (hr : 0<r) (hR : 0<R) : 0<coeff n r R :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem residual (hX : LipschitzWith 2 X) :
    (∫ x in C, ‖fderiv ℝ (fun x => x-X x) x‖) =
      ∫ x in C, ‖fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)‖ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=C)
    (hX.ae_differentiableAt (μ:=volume))] with x hx
  change ‖fderiv ℝ (fun x => id x-X x) x‖ = _
  rw [fderiv_sub (differentiableAt_id) hx,fderiv_id,norm_sub_rev]

theorem estimate (hz : 0∈S.carrier) (hv : volume.real S.carrier≤2)
    (ha : IsCompact A) (ca : Convex ℝ A) (hn : A.Nonempty)
    (hr : 0<r) (hR : 0<R) (hB : ball 0 r ⊆ S.carrier)
    (hC : S.carrier ⊆ closedBall 0 R)
    (hF : LipschitzWith K F) (hh : ∀ x∈S.carrier, infDist x A ≤ ‖F x-w‖)
    (he : (∫ x in S.carrier, ‖fderiv ℝ F x‖) ≤ ε)
    (hp : (∫ x in S.carrier, ‖F x-w‖) ≤ 2*R*2^n*ε) :
    volume.real (S.carrier \ A) ≤ coeff n r R*ε := by
  have hε := (integral_nonneg fun _ => norm_nonneg _).trans he
  rcases lt_or_ge (2*R*2^n*ε) (cutoff n r) with hs|hs

  · have hi : (∫ x in S.carrier, infDist x A) < cutoff n r := by
      exact lt_of_le_of_lt (setIntegral_mono_on
        ((continuous_infDist_pt A).continuousOn.integrableOn_compact S.cp)
        ((hF.continuous.sub continuous_const).norm.continuousOn.integrableOn_compact S.cp)
        S.cp.measurableSet hh) (hp.trans_lt hs)
    have h₁ := core ha ca hn S.cp hr hB hi
    have h₂ := trace hz hC ha ca (by positivity) h₁ hF hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<r/4)]
    linarith only [h₂,mul_le_mul_of_nonneg_left he hR.le,
      mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤2*2^n)]
  refine (measureReal_mono diff_subset S.cp.measure_lt_top.ne).trans
    (hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (cutoff_pos n hr)]
  linarith only [hs]

theorem finish (ha : IsCompact A) (ca : Convex ℝ A) (hc : IsCompact C) (cc : Convex ℝ C)
    (hv : 1≤volume.real C) (hv' : volume.real C≤2) (hr : 0<r) (hR : 0<R)
    (hB : ball 0 r ⊆ C) (hC : C ⊆ closedBall 0 R)
    (hX : LipschitzWith 2 X) (h : X '' C ⊆ A)
    (he : (∫ x in C, ‖fderiv ℝ X x - ContinuousLinearMap.id ℝ (Space n)‖) ≤ ε) :
    ∃ w : Space n, volume.real (C \ ((fun x => w+x) '' A)) ≤ coeff n r R*ε := by
  let S : Base n := ⟨C,hc,cc,zero_lt_one.trans_le hv⟩
  let F := fun x => x-X x
  have hF : LipschitzWith (1+2) F := LipschitzWith.id.sub hX
  have hf : (∫ x in S.carrier, ‖fderiv ℝ F x‖) ≤ ε := (residual (C:=S.carrier) hX).trans_le he
  obtain ⟨w,hw⟩ := poincare (S:=S) hR hC hF
  have hz := hB (mem_ball_self hr)
  have hp := hw.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  refine ⟨w,estimate (S:=S) hz hv' (ha.image (continuous_const.add continuous_id))
    (ca.translate w) ⟨_,X 0,h ⟨0,hz,rfl⟩,rfl⟩ hr hR hB hC hF ?_ hf hp⟩
  intro x hx
  have hh : w+X x ∈ (fun y => w+y) '' A := ⟨X x,h ⟨x,hx,rfl⟩,rfl⟩
  refine (infDist_le_dist_of_mem (x:=x) hh).trans_eq ?_
  rw [dist_eq_norm,show x-(w+X x)=F x-w by unfold F;abel]

end Planar.LQ
