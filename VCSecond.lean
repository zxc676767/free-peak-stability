import VCCubic
import VModel
import BLOrder

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


theorem diff_eq (hf : Law s f) (hg : Law s g)
    (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n) :
    BL.diff n F G =ᵐ[volume] (fun t => V.lift g t - V.lift f t) := by
  filter_upwards [ae_ne_real 0] with t ht
  rcases lt_or_gt_of_ne ht with e|e
  · rw [BL.diff,if_neg (not_lt.mpr e.le),V.lift,V.lift,p_zero (info_nn hf) e,
      p_zero (info_nn hg) e,sub_zero]
  simp only [V.lift,p,hF t e,hG t e,BL.diff,if_pos e,mul_sub]

theorem diff_tv (hf : Law s f) (hg : Law s g)
    (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n) :
    V.tv (V.lift f) (V.lift g) = (∫ t,|BL.diff n F G t|)/2 := by
  rw [V.tv,← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [diff_eq hf hg hF hG] with t ht
  by_cases he : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from he),ht,abs_sub_comm]
  rw [indicator_of_not_mem (show t ∉ Ioi (0:ℝ) from he),BL.diff,if_neg he,abs_zero]

theorem second (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : mean f = mean g)
    (hd : D =ᵐ[volume] (fun t => V.lift g t - V.lift f t)) :
    Balanced D ∧ Integrable (fun t => D t*t^2) ∧
      (∫ t,D t*t^2) = variance g - variance f := by
  letI := hf.sampling_prob
  letI := hg.sampling_prob
  obtain ⟨hi,h₂,_⟩ := hf.moments hn hs
  obtain ⟨hj,h₃,_⟩ := hg.moments hn hs
  have hi' := p_second (info_meas hf) hi h₂
  have hj' := p_second (info_meas hg) hj h₃
  have h : (fun t => D t*t^2) =ᵐ[volume] (fun t => V.lift g t*t^2 - V.lift f t*t^2) := by
    filter_upwards [hd] with t ht
    rw [ht,sub_mul]
  refine ⟨(balanced (info_meas hf) (info_meas hg) hi hj he).replace hd,
    (hj'.sub hi').congr h.symm,?_⟩
  unfold mean at he
  rw [integral_congr_ae h]
  unfold V.lift variance mean
  rw [integral_sub hj' hi',p_square (info_meas hg) hj h₃,p_square (info_meas hf) hi h₂,
    var_eq hi h₂,var_eq hj h₃,he]
  ring

end Planar.V.Cmp
