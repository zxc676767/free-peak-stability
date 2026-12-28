import LCResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
attribute [local instance] unit_prob
variable {s : ℝ} {F L : ℝ → ℝ} {A : ℝ → Set ℝ} {B : ℝ → Set (ℝ×ℝ)}

theorem median_cost {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {D : ℝ → Set Ω} (h : FG.QuantileData μ U D F) :
    ∃ q : ℝ, 0<q ∧ (∫ x, |1-U x/q| ∂μ) = F 0 := by
  obtain ⟨q,hq,hx⟩ := h.split 0 (by norm_num)
  refine ⟨q,hq,?_⟩
  have he := tilt_affine h (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num) 1 (1/q)
  rw [mul_one] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [hx] with x ht
  rw [one_div,inv_mul_eq_div]
  by_cases hd : x ∈ D 0
  · rw [tilt_on hd,sub_zero,one_mul,abs_of_pos (sub_pos.mpr ((div_lt_one hq).mpr (ht.1 hd)))]
  · rw [tilt_off hd,sub_zero,neg_one_mul,abs_of_neg (sub_neg.mpr ((one_lt_div hq).mpr (ht.2 hd)))]

theorem tiny_point {p : ℝ → Prop} (h : ∀ᵐ r ∂unit, p r)
    {x : ℝ} (hx : 0<x) : ∃ r : ℝ, 0<r ∧ r<x ∧ p r := by
  by_contra! hn
  have hd : volume (Ioo 0 (min x 1)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp h))
    intro r hr
    exact fun hh => hn r hr.1 (lt_of_lt_of_le hr.2 (min_le_left _ _))
      (hh ⟨hr.1,hr.2.le.trans (min_le_right _ _)⟩)
  rw [Real.volume_Ioo,sub_zero] at hd
  exact (ENNReal.ofReal_pos.mpr (lt_min hx one_pos)).ne' hd
end Planar.LB
