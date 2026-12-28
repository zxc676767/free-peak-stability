import RefCalls
import CXNoise

/-! Quantitative form of centered convex order. The positive-part
square detects the entire lower tail before lifting. Adding a
nonnegative independent noise can only diminish this tail term. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open CX

def lowTest (d : ℝ) := (Ioo (0:ℝ) d).indicator (fun t => (d-t)^2)

theorem lowTest_meas (d : ℝ) : Measurable (lowTest d) :=
  (show Measurable (fun t : ℝ => (d-t)^2) by fun_prop).indicator measurableSet_Ioo

theorem lowTest_nonneg (d t : ℝ) : 0 ≤ lowTest d t :=
  indicator_nonneg (fun _ _ => sq_nonneg _) t

theorem lowTest_bound (d t : ℝ) : lowTest d t ≤ d^2 := by
  by_cases h : t ∈ Ioo 0 d
  · rw [lowTest,indicator_of_mem h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.2.le) (sub_le_self _ h.1.le) 2
  · rw [lowTest,indicator_of_not_mem h]
    exact sq_nonneg _

theorem lowTest_shift (d t : ℝ) {u : ℝ} (hu : 0 ≤ u) : lowTest d (t+u) ≤ lower d t := by
  by_cases h : t+u ∈ Ioo 0 d
  · rw [lowTest,indicator_of_mem h,lower]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.2.le)
      ((sub_le_sub_left (le_add_of_nonneg_right hu) d).trans (le_max_left _ _)) 2
  · rw [lowTest,indicator_of_not_mem h]
    exact sq_nonneg _

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ω' → ℝ} {d : ℝ}

theorem lowTest_integrable {f : Ω → ℝ} (hm : Measurable f) (d : ℝ) :
    Integrable (lowTest d ∘ f) μ := by
  refine (integrable_const (d^2)).mono' ((lowTest_meas d).comp hm).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (lowTest_nonneg _ _)]
  exact lowTest_bound _ _

theorem lowTest_identity (ν : Measure Ω') (Y : Ω' → ℝ) (d : ℝ) :
    (∫ t in Ioo (0:ℝ) d, (d-t)^2 * p ν Y t) = ∫ t, p ν Y t * lowTest d t := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  simp [lowTest,indicator,mul_ite,mul_comm]

theorem lowTest_pos (hm : Measurable Y) (hd : 0 < d)
    (hp : ∀ t : ℝ, 0 < t → 0 < p ν Y t) :
    0 < (∫ t in Ioo (0:ℝ) d, (d-t)^2 * p ν Y t) := by
  have hz : Measurable (Z Y) := (hm.comp measurable_fst).add measurable_snd
  have hi := (weighted_iff (μ:=ν) hm (lowTest_meas d)).mpr (lowTest_integrable hz d)
  rw [lowTest_identity]
  apply (integral_pos_iff_support_of_nonneg
    (fun t => mul_nonneg (p_nonneg ν Y t) (lowTest_nonneg d t)) hi).mpr
  have hv : 0 < volume (Ioo (0:ℝ) d) := by simp [Real.volume_Ioo,hd]
  apply hv.trans_le
  apply measure_mono
  intro t ht
  change p ν Y t * lowTest d t ≠ 0
  rw [lowTest,indicator_of_mem ht]
  exact (mul_pos (hp t ht.1) (pow_pos (sub_pos.mpr ht.2) 2)).ne'

theorem lowTest_le (hm : Measurable Y) (hl : Integrable (fun y => lower d (Y y)) ν) :
    (∫ t in Ioo (0:ℝ) d, (d-t)^2 * p ν Y t) ≤ ∫ y, lower d (Y y) ∂ν := by
  have hz : Measurable (Z Y) := (hm.comp measurable_fst).add measurable_snd
  have hi := lowTest_integrable (μ:=ν.prod noise) hz d
  rw [lowTest_identity,weighted hm (lowTest_meas d) hi]
  change (∫ z, (lowTest d ∘ Z Y) z ∂ν.prod noise) ≤ _
  rw [integral_prod _ hi]
  apply integral_mono hi.integral_prod_left hl
  intro y
  have hu := lowTest_integrable (μ:=noise)
    (show Measurable (fun u => Y y + u) by fun_prop) d
  have hb := integral_mono_ae hu (integrable_const (lower d (Y y)))
    (noise_nonneg.mono fun _ hu => lowTest_shift d (Y y) hu)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hb
  exact hb

theorem variance_gap (hx : Integrable X μ) (hy : Integrable Y ν)
    (h2x : Integrable (fun x => X x ^ 2) μ) (h2 : Integrable (fun y => Y y ^ 2) ν)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ X x) (hm : Measurable Y) (hd : 0 < d)
    (he : (∫ x, X x ∂μ) + d = ∫ y, Y y ∂ν)
    (ho : Center.ConvexOrder μ (fun x => X x+d) ν Y)
    (hp : ∀ t : ℝ, 0 < t → 0 < p ν Y t) :
    0 < (∫ t in Ioo (0:ℝ) d, (d-t)^2 * p ν Y t) ∧
    (∫ t in Ioo (0:ℝ) d, (d-t)^2 * p ν Y t) ≤
      (∫ y, (Y y - ∫ z, Y z ∂ν)^2 ∂ν) - (∫ x, (X x - ∫ z, X z ∂μ)^2 ∂μ) :=
  ⟨lowTest_pos hm hd hp,(lowTest_le hm (side_integrals hy h2 d).2.1).trans
    (shifted_gap hx hy h2x h2 h0 he ho)⟩

end Planar.Ref
