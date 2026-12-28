import TPModel
import PRCont

/-! A crossing of the two lifted densities exists on the open interval
even when there is mass at the peak in the unlifted law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem somewhere_le {F G : ℝ → ℝ}
    (hi : IntegrableOn F (Ioi 0)) (hj : IntegrableOn G (Ioi 0))
    (he : (∫ t in Ioi (0:ℝ), F t) = ∫ t in Ioi (0:ℝ), G t) :
    ∃ t > 0, F t ≤ G t := by
  by_contra! hh
  have hp (t : ℝ) (ht : 0 < t) : 0 < F t - G t := sub_pos.mpr (hh _ ht)
  have hg : 0 < ∫ t in Ioi (0:ℝ), (F t-G t) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) (hi.sub hj)).mpr ?_
    exact (Measure.measure_Ioi_pos volume (0:ℝ)).trans_le (measure_mono
      fun t ht => ⟨(hp t ht).ne',ht⟩)
  rw [integral_sub hi hj,he,sub_self] at hg
  exact lt_irrefl _ hg

theorem crossing (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ t > 0, M f * volume.real (level f t) = normC n s * (T s t)^n := by
  letI := hf.sampling_prob
  let F := p (sampling f) (information f)
  let G := p (Center.cube n) (Center.W n s)
  have hi : IntegrableOn F (Ioi 0) := (p_int _ (info_meas hf)).integrableOn
  have hj : IntegrableOn G (Ioi 0) := (p_int _ (Center.W_measurable n s)).integrableOn
  have he : (∫ t in Ioi (0:ℝ), F t) = ∫ t in Ioi (0:ℝ), G t := by
    rw [← integral_Ici_eq_integral_Ioi,← integral_Ici_eq_integral_Ioi]
    calc
      _ = ∫ y, F y := setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy => p_zero (info_nn hf) (lt_of_not_ge hy)
      _ = ∫ y, G y := (p_mass _ (info_meas hf)).trans
        (p_mass _ (Center.W_measurable n s)).symm
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy => p_zero (Ref.W_nonneg hs) (lt_of_not_ge hy)).symm
  obtain ⟨x,hx,hx'⟩ := somewhere_le hi hj he
  obtain ⟨y,hy,hy'⟩ := somewhere_le hj hi he.symm
  obtain ⟨H,hH,hv⟩ := info_arc hf hn
  have hc : ContinuousOn F (Ioi 0) := by
    refine (show ContinuousOn (fun t => Real.exp (-t)*H t^n) (Ioi (0:ℝ)) from
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul ((PR.cont hH).pow n)).congr ?_
    intro t ht
    unfold F
    rw [p,hv t ht]
  have hd : ContinuousOn G (Ioi 0) := by
    refine (show ContinuousOn (fun t => Real.exp (-t)*(normC n s * (T s t)^n)) (Ioi (0:ℝ)) from
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_const.mul ((T_continuous s).continuousOn.pow n))).congr ?_
    exact fun _ ht => reference_density hs ht
  obtain ⟨t,ht,hh⟩ := isPreconnected_Ioi.intermediate_value (show x ∈ Ioi (0:ℝ) from hx)
    (show y ∈ Ioi (0:ℝ) from hy) (hc.sub hd) (show (0:ℝ) ∈ Icc ((F-G) x) ((F-G) y) from
      ⟨sub_nonpos.mpr hx',sub_nonneg.mpr hy'⟩)
  refine ⟨t,ht,?_⟩
  have hh' : p (sampling f) (information f) t = p (Center.cube n) (Center.W n s) t :=
    sub_eq_zero.mp hh
  rw [reference_density hs ht,p,tilt_info hf] at hh'
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hh'

end Planar.TD
