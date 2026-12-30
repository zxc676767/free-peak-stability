import Z9TTail
import Z9SScale
import Z7LQuant
import JAMoment
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1

variable {X W : ℝ → ℝ}


theorem Y_mono (hw : 0 ≤ w) : MonotoneOn (Y f w) I := by
  intro u hu v hv huv
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Z7.qmono _ hu hv huv) _) hw

theorem Y_meas (f : Space n → ℝ) (w : ℝ) : Measurable (Y f w) :=
  measurable_const.mul ((quantile_meas _).sub measurable_const)

theorem Y_mp (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n) :
    MeasurePreserving (Y f w) unitM (Z9S.law f b) := by
  letI := hf.sampling_prob
  letI : IsProbabilityMeasure (Z9R.original f) :=
    isProbabilityMeasure_map (CX.info_meas hf).aemeasurable
  refine ⟨Y_meas f w,?_⟩
  rw [Z9S.push_law hf hv hb hw]
  change _ = (Z9R.original f).map _
  conv_rhs => rw [←(quantile_mp (Z9R.original f)).map_eq,
    Measure.map_map (by fun_prop) (quantile_meas _)]
  rfl

theorem Y_rank (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n) :
    Rank (Y f w) ∧ Integrable (fun u => Y f w u^2) unitM ∧
    (∫ u, Y f w u^2 ∂unitM) = b := by
  obtain ⟨hi,hj,he,hs⟩ := Z9S.law_moments hn hf hv
    (show 0 < b by rw [hb]; positivity)
  have ht := Y_mp hf hv hb hw
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  refine ⟨⟨Y_mono (by rw [hw]; positivity),
    (ht.integrable_comp measurable_id.aestronglyMeasurable).mpr hi,?_⟩,
    (ht.integrable_comp hm.aestronglyMeasurable).mpr hj,?_⟩
  · change (∫ u, id (Y f w u) ∂unitM) = 0
    rw [←integral_map ht.measurable.aemeasurable measurable_id.aestronglyMeasurable,ht.map_eq]
    exact he
  rw [←integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable,ht.map_eq]
  exact hs

def gammaQ (n : ℕ) (u : ℝ) := (quantile (JA.law (n:ℝ)) u-n)/Real.sqrt n

theorem gamma_rank (hn : 0 < n) :
    Rank (gammaQ n) ∧ Integrable (fun u => gammaQ n u^2) unitM ∧
    (∫ u, gammaQ n u^2 ∂unitM) = 1 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ht := quantile_mp (JA.law (n:ℝ))
  have hm := JA.moments hn'
  have hg : MonotoneOn (gammaQ n) I := by
    intro u hu v hv huv
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Z7.qmono _ hu hv huv) _) (Real.sqrt_nonneg _)
  have hs : Measurable (fun x : ℝ => (x-n)^2) := by fun_prop
  have hi : Integrable (fun u => quantile (JA.law (n:ℝ)) u-n) unitM :=
    (ht.integrable_comp hm.meas.aestronglyMeasurable).mpr hm.one
  have hj : Integrable (fun u => (quantile (JA.law (n:ℝ)) u-n)^2) unitM :=
    (ht.integrable_comp hs.aestronglyMeasurable).mpr hm.two
  refine ⟨⟨hg,hi.div_const _,?_⟩,?_,?_⟩
  · unfold gammaQ
    rw [integral_div,←integral_map ht.measurable.aemeasurable hm.meas.aestronglyMeasurable,
      ht.map_eq,hm.mean,zero_div]
  · simp only [gammaQ,div_pow]
    exact hj.div_const _
  simp only [gammaQ,div_pow,Real.sq_sqrt hn'.le]
  rw [integral_div,←integral_map ht.measurable.aemeasurable hs.aestronglyMeasurable,
    ht.map_eq,hm.variance,div_self hn'.ne']

theorem Contract.mono (h : Contract f) (hw : w = 1/Real.sqrt n) :
    MonotoneOn (fun u => gammaQ n u-Y f w u) I := by
  intro u hu v hv huv
  have e := mul_le_mul_of_nonneg_left (h hu hv huv)
    (one_div_nonneg.mpr (Real.sqrt_nonneg (n:ℝ)))
  simp only [gammaQ,Y,hw,div_eq_mul_inv] at e ⊢
  linarith only [e]

end Planar.Z9T