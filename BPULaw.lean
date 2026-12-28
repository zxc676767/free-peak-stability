import BPChange

/-! Computing the radial law by identifying weighted cumulative measures. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

theorem interval_initial (s y : ℝ) : Ioc 0 (T s y) ⊆ interval s := by
  intro t ht
  refine ⟨ht.1,?_⟩
  rcases le_total s 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h ht.1.le).trans_lt zero_lt_one
  · exact (mul_le_mul_of_nonneg_left ht.2 h).trans_lt (cap_above s y)

theorem U_weighted (hs : 0 < 1+(n:ℝ)*s) (y : ℝ) :
    Ref.weighted ((U_law n s).map (time s)) (Iic y) =
      ∫⁻ t in Ioc 0 (T s y), ENNReal.ofReal (radial n s t) := by
  have hm : Measurable (fun t => ENNReal.ofReal (trunc y (time s t))) :=
    ((Real.measurable_exp.indicator (measurableSet_Iic (a:=y))).comp
    (time_meas s)).ennreal_ofReal
  rw [weighted_cdf _ (time_meas s),U_law,lintegral_withDensity_eq_lintegral_mul _
    ((radial_meas n s).mul (psi_meas s)).ennreal_ofReal hm,
    ← Measure.restrict_restrict_of_subset (interval_initial s y),← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (interval_meas s)] with t ht
  simp only [Pi.mul_apply,trunc,indicator,mem_Iic,time_le ht,mem_Ioc,ht.1,true_and]
  split
  · rw [psi,← ENNReal.ofReal_mul (mul_nonneg (radial_nn hs ht.1) (Real.exp_pos _).le),
      mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  · simp

theorem time_U_law (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (U_law n s).map (time s) = (cube n).map (W n s) := by
  apply weighted_identifies
  intro y
  rw [U_weighted hs]
  rcases le_or_gt y 0 with hy|hy
  · have ht := ((T_strict s).monotone hy).trans_eq (T_zero s)
    rw [Ioc_eq_empty_of_le ht,Measure.restrict_empty,lintegral_zero_measure,weighted_W_zero hn hs hy]
  rw [radial_int hn hs (T_pos s hy),weighted_W,trunc_integral,(tilted_exact hs).2 y hy]

theorem U_law_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (cube n).map (fun x => T s (W n s x)) = U_law n s := by
  have hU : ∀ᵐ t ∂U_law n s, t ∈ interval s :=
    (ae_restrict_mem (μ:=volume) (interval_meas s)).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
  change (cube n).map (T s ∘ W n s) = _
  rw [← Measure.map_map (T_continuous s).measurable (W_measurable n s),← time_U_law hn hs,
    Measure.map_map (T_continuous s).measurable (time_meas s),
    Measure.map_congr (show T s ∘ time s =ᵐ[U_law n s] id from hU.mono fun _ ht => T_time ht),
    Measure.map_id]

end Planar.BP

