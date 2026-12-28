import TLRealize
import BPULaw

/-! Exponentially tilting the restricted reference law recovers
exactly the unnormalized truncated radius. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.TL
open Ref CX BP ND Dimension
variable {n : ℕ} {s a b t y m : ℝ} {f : Space n → ℝ}

theorem U_mem (n : ℕ) (s : ℝ) : ∀ᵐ x ∂U_law n s, x ∈ BP.interval s :=
  (ae_restrict_mem (μ:=volume) (interval_meas s)).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem time_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (BP.time s) (U_law n s) := by
  have hi : Integrable id ((U_law n s).map (BP.time s)) := by
    rw [time_U_law hn hs,integrable_map_measure measurable_id.aestronglyMeasurable
      (Center.W_measurable n s).aemeasurable]
    exact Ref.W_integrable hs
  exact hi.comp_measurable (time_meas s)

theorem U_tilt (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    tilt (U_law n s) (BP.time s) y = normC n s * Ref.T s y ^ n := by
  trans ∫ t in Iic y, Real.exp t ∂(U_law n s).map (BP.time s)
  · exact (setIntegral_map measurableSet_Iic Real.measurable_exp.aestronglyMeasurable
      (time_meas s).aemeasurable).symm
  rw [time_U_law hn hs,setIntegral_map measurableSet_Iic
    Real.measurable_exp.aestronglyMeasurable (Center.W_measurable n s).aemeasurable]
  exact (tilted_exact hs).2 _ hy

theorem cut_tilt (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) (hy : 0 < y) :
    tilt ((U_law n s).restrict (Iic a)) (BP.time s) y =
      normC n s * BP.low s a y ^ n := by
  have hh : ({t | BP.time s t ≤ y} ∩ Iic a : Set ℝ) =ᵐ[U_law n s]
      {t | BP.time s t ≤ min y (BP.time s a)} := by
    filter_upwards [U_mem n s] with t ht
    apply propext
    change BP.time s t ≤ y ∧ t ≤ a ↔ BP.time s t ≤ min y (BP.time s a)
    rw [le_min_iff,(MT.time_strict s).le_iff_le ht ha]
  rw [tilt,Measure.restrict_restrict (measurableSet_le (time_meas s) measurable_const),
    setIntegral_congr_set hh]
  trans normC n s * (Ref.T s (min y (BP.time s a)))^n
  · exact U_tilt hn hs (lt_min hy (MT.time_pos ha))
  rw [(T_strict s).monotone.map_min,T_time ha]
  rfl

theorem cut_moment (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) (j : ℕ) :
    (∫ y, p ((U_law n s).restrict (Iic a)) (BP.time s) y * y^j) =
      normC n s * BP.moment n (BP.low s a) j := by
  have hp : ∀ᵐ x ∂(U_law n s).restrict (Iic a), 0 ≤ BP.time s x :=
    ae_restrict_of_ae ((U_mem n s).mono fun _ hx => (MT.time_pos hx).le)
  rw [moment,← integral_const_mul,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ae_ne_real 0] with y hy
  rcases lt_or_gt_of_ne hy with h|h
  · rw [p_zero hp h,zero_mul,
      indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from not_lt.mpr h.le)]
  rw [p,cut_tilt hn hs ha h,indicator_of_mem (show y ∈ Ioi (0:ℝ) from h)]
  ring

end Planar.TL
