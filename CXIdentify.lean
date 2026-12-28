import CXEqual
import Remark83
import RefAllTilt

/-! At maximal mean the information variable has the exact reference
law. A jump at zero is ruled out by continuity of the model at zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

open scoped Topology

theorem Law.mean_levels (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ x,information f x ∂sampling f) = mu n s ↔
    ∀ y > 0, M f * volume.real (level f y) = Ref.normC n s * Ref.T s y ^ n := by
  letI := h.sampling_prob
  obtain ⟨_,_,hm⟩ := h.matching hn hs
  rw [← Ref.W_mean hs,hm.eq_iff (h.moments hn hs).1 (Ref.W_integrable hs)]
  exact forall_congr' fun t => forall_congr' fun ht => by
    rw [tilt_info h, tilt, (Ref.tilted_exact hs).2 t ht]

theorem Law.weighted_info (h : Law s f) (t : ℝ) :
    Ref.weighted ((sampling f).map (information f)) (Iic t) =
      ENNReal.ofReal (tilt (sampling f) (information f) t) := by
  letI := h.sampling_prob
  have hi : Integrable (fun x => Ref.trunc t (information f x)) (sampling f) := by
    have hm := (Real.measurable_exp.indicator (measurableSet_Iic (a:=t))).comp (info_meas h)
    refine (integrable_const (Real.exp t)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : information f x ≤ t
    · simp only [Ref.trunc, Function.comp_apply, indicator_of_mem (mem_Iic.mpr hx),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hx
    · simp only [Ref.trunc, Function.comp_apply, indicator_of_not_mem (show information f x ∉ Iic t from hx),
        norm_zero]
      exact (Real.exp_pos _).le
  rw [Ref.weighted_cdf _ (info_meas h),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
      indicator_nonneg (fun t _ => (Real.exp_pos t).le) _),tilt,
    ← integral_indicator (measurableSet_le (info_meas h) measurable_const)]
  simp only [Ref.trunc,indicator,mem_Iic,mem_setOf_eq]

theorem Law.mean_iff_map (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ x,information f x ∂sampling f) = mu n s ↔
    (sampling f).map (information f) = (cube n).map (W n s) := by
  constructor
  · intro he
    have hh := (h.mean_levels hn hs).mp he
    have hlt (t : ℝ) (ht : 0 < t) :
        Ref.weighted ((sampling f).map (information f)) (Iic t) =
          ENNReal.ofReal (Ref.normC n s * Ref.T s t ^ n) := by
      rw [h.weighted_info,tilt_info h,hh t ht]
    apply Ref.weighted_identifies
    intro t
    rcases lt_or_ge 0 t with ht|ht
    · rw [hlt t ht, Ref.weighted_W, Ref.trunc_integral, (Ref.tilted_exact hs).2 t ht]
    rw [Ref.weighted_W_zero hn hs ht]
    have hl : Tendsto (fun y => ENNReal.ofReal (Ref.normC n s * Ref.T s y ^ n))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun y => ENNReal.ofReal (Ref.normC n s * Ref.T s y ^ n)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul ((Ref.T_continuous s).pow n))
      simpa only [Ref.T_zero,zero_pow hn.ne',mul_zero,ENNReal.ofReal_zero] using
        (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← hlt y hy]
    exact measure_mono (Iic_subset_Iic.mpr (ht.trans (le_of_lt hy)))
  · intro he
    have hu := congrArg (fun P : Measure ℝ => ∫ t,t ∂P) he
    change (∫ t, id t ∂(sampling f).map (information f)) = (∫ t, id t ∂(cube n).map (W n s)) at hu
    rw [integral_map (info_meas h).aemeasurable measurable_id.aestronglyMeasurable,
      integral_map (W_measurable n s).aemeasurable measurable_id.aestronglyMeasurable] at hu
    exact hu.trans (Ref.W_mean hs)

end Planar.ND
