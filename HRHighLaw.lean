import HRGamma
import HDUpper
import BLModel

/-! For any upper extremizer the translated random variable, under the
actual product measure with the added noise, has the conditional gamma law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

open HD

theorem high_test (h : Law 0 f) (hc : 0 < c) (hp : ProfileOf f (BP.high 0 c))
    {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable (fun z => φ (Z (information f) z + c)) ((sampling f).prod noise)) :
    (∫ z, φ (Z (information f) z + c) ∂(sampling f).prod noise) =
      ∫ y, φ y ∂kernelLaw n (Ioi c) (H n c) := by
  letI := h.sampling_prob
  have hh : Measurable (fun t => φ (t+c)) := hm.comp (measurable_id.add_const _)
  have hH := H_pos n hc
  rw [← CX.weighted (info_meas h) hh hi,kernelLaw,integral_withDensity_eq_integral_toReal_smul
    (((w_cont n).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_left_eq_self _ c]
  apply integral_congr_ae
  filter_upwards [ae_ne_real (0:ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with he|he
  · rw [p_zero (info_nn h) he,zero_mul,indicator_of_not_mem
      (show c+t ∉ Ioi c by simp [not_lt.mpr he.le])]
  have hcp := add_pos hc he
  rw [p,tilt_info h,hp t he,upper_lift_zero,indicator_of_mem (show c+t ∈ Ioi c by
    exact lt_add_of_pos_right _ he),w,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp only [BP.high,Ref.T,↓reduceIte,add_comm t c,neg_add,Real.exp_add,Real.exp_neg c]
  field_simp

theorem high_distribution (h : Law 0 f) (hc : 0 < c) (hp : ProfileOf f (BP.high 0 c)) :
    ((sampling f).prod noise).map (fun z => Z (information f) z + c) =
      given (gammaSucc n) (Ici c) := by
  letI := h.sampling_prob
  rw [(gamma_high n hc).2]
  have hm : Measurable (fun z => Z (information f) z + c) :=
    (((info_meas h).comp measurable_fst).add measurable_snd).add_const _
  haveI : IsFiniteMeasure (kernelLaw n (Ioi c) (H n c)) := by
    constructor
    rw [kernel_total n measurableSet_Ioi (Ioi_subset_Ioi hc.le) (H_pos n hc)]
    exact ENNReal.ofReal_lt_top
  ext1 A hA
  have hφ : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hA,
    ← integral_indicator_one hA,integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  apply high_test h hc hp hφ
  have he : (fun z => A.indicator (1 : ℝ → ℝ) (Z (information f) z + c)) =
      ((fun z => Z (information f) z + c) ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
    funext z
    exact indicator_comp_right (fun z => Z (information f) z + c)
  rw [he]
  exact (integrable_const _).indicator (hA.preimage hm)

end Planar.HR
