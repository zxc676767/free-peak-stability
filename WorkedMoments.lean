import Minus87
import Theorem86

/-! Exact profile and integral calculations for the example following 8.8.
All W evaluations start at the integral definition on radii. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta

theorem bent_profileP {ν : Measure ℝ} [IsProbabilityMeasure ν] {a c v : ℝ}
    (h : Profile (bent a c) ν) (ha : a ∈ Ioo (0:ℝ) 1) (hv : 0 < v) :
    P ν v = profileP 0 c a v := by
  obtain ⟨μ,hμ,hs,he,hm,ht⟩ := h.representation
  have g := U_gap μ v
  rw [← hm v hv,← ht v hv,← (radius_moments hs he hv).2] at g
  have hpow : a^v = a-(v-1)*(a*tailPow v a) := by linarith only [tailPow_link v ha]
  apply (show P ν v = U v (mStar (bent a c) v) - v*(1-v)*radiusW (bent a c) v/2
    by linarith only [g]).trans
  rw [bent_mStar c hv ha,bent_radiusW c hv ha,hsq hv ha.1.le,rho_hinge_all ha hv,
    pi_hinge_all ha hv,profileP_eval _ _ _ hv,Real.rpow_add_one ha.1.ne',hpow,U]
  field_simp
  ring

theorem worked_minus :
    MinCandidate (1/2) (1/2) (1/4) (1/16) (8/9) ∧
      radiusW (bent (1/16) (8/9)) (1/2) = 1/3 := by
  have hq : (0:ℝ) < 1/2 := by norm_num
  have ha : (1/16:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he : (1/16:ℝ)^(1/2:ℝ) = 1/4 := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have ht : tailPow (1/2) (1/16) = 6 := by
    have h := tailPow_link (1/2) ha
    rw [he] at h
    linarith only [h]
  refine ⟨⟨ha,by norm_num,by norm_num,?_⟩,?_⟩
  · rw [Prescribed,bent_mStar _ hq ha,bent_radiusH _ hq ha,rho_hinge_all ha hq,
      pi_hinge_all ha hq,ht,he]
    norm_num
  · rw [bent_radiusW _ hq ha,hsq hq ha.1.le,rho_hinge_all ha hq,
      pi_hinge_all ha hq,ht,he]
    norm_num

theorem worked_plus :
    Candidate (1/2) (1/2) (1/4) (1/4) (1/4) ∧
      radiusW (Dplus (1/4) (1/4)) (1/2) = 3/8 := by
  have hq : (0:ℝ) < 1/2 := by norm_num
  have ha : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he : (1/4:ℝ)^(1/2:ℝ) = 1/2 := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have ht : tailPow (1/2) (1/4) = 2 := by
    have h := tailPow_link (1/2) ha
    rw [he] at h
    linarith only [h]
  refine ⟨⟨⟨ha.1.le,ha.2⟩,ha,?_⟩,?_⟩
  · rw [Prescribed,radiusH,mStar_plus _ ha hq,mStar_plus _ ha (by norm_num : (0:ℝ) < 1/2+1),
      tailPow_next ha hq,he,ht]
    norm_num
  · rw [radiusW_eq_auxW _ (fun _ h => Dplus_as_z _ _ h.1),auxW,
      rho_zPlus _ ha hq,pi_zPlus_sq _ ha hq]
    rw [rho_hinge_all ha hq,pi_hinge_all ha hq,he,ht]
    norm_num

end Planar
