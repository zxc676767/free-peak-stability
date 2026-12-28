import BPBase
import BLModel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def tail (t u : ℝ) := if t < u then (1:ℝ) else 0

theorem tail_meas (t : ℝ) : Measurable (tail t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem tail_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hx : Measurable X) (t : ℝ) : Integrable (fun x => tail t (X x)) μ :=
  (integrable_const (1:ℝ)).mono' ((tail_meas t).comp hx).aestronglyMeasurable
    (Eventually.of_forall fun x => by simp only [tail]; split <;> simp)

theorem noise_tail (a t : ℝ) :
    (∫ u,tail t (a+u) ∂noise) = min 1 (Real.exp (a-t)) := by
  rcases le_or_gt a t with h|h
  · have e : (fun y => CX.k a y * tail t y) =
        (Ioi t).indicator (fun y => Real.exp a * Real.exp (-y)) := by
      ext y
      by_cases hy : t < y
      · simp [CX.k,tail,hy,h.trans hy.le,indicator,sub_eq_add_neg,Real.exp_add]
      simp [tail,hy,indicator]
    rw [← k_integral,e,integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_exp_neg_Ioi,min_eq_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)),
      sub_eq_add_neg,Real.exp_add]
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h.le))]
    calc
      _ = ∫ _ : ℝ, (1:ℝ) ∂noise := integral_congr_ae (by
        filter_upwards [noise_nonneg] with u hu
        exact if_pos (h.trans_le (le_add_of_nonneg_right hu)))
      _ = _ := by simp

theorem lift_meas (h : Law s f) : Measurable (Z (information f)) :=
  ((info_meas h).comp measurable_fst).add measurable_snd

def survival (f : Space n → ℝ) (t : ℝ) :=
  ∫ z,tail t (Z (information f) z) ∂(sampling f).prod noise

theorem survival_eq (h : Law s f) (t : ℝ) :
    survival f t = ∫ x,min (f x) (M f * Real.exp (-t)) := by
  letI := h.sampling_prob
  rw [survival,integral_prod _ (tail_int (lift_meas h) t)]
  simp only [Z,noise_tail]
  rw [sampling,integral_withDensity_eq_integral_toReal_smul h.usc.measurable.ennreal_ofReal
       (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul,mul_min_of_nonneg _ _ (h.nonneg _),mul_one]
  rcases (h.nonneg x).eq_or_lt with he|hp
  · rw [← he,zero_mul,min_self,min_eq_left (mul_pos h.M_eq.1 (Real.exp_pos _)).le]
  rw [sub_eq_add_neg,Real.exp_add,information,Real.exp_log (div_pos h.M_eq.1 hp),
      ← mul_assoc,mul_div_cancel₀ _ hp.ne']

end Planar.BL
