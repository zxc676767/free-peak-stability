import Z9GCdf
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}

open JA

def G (n : ℕ) (p : ℝ) :=
  ∫ u in Ioi p, (quantile (law n) u - n) / Real.sqrt n ∂unitM

theorem G_cdf (hn : 0 < n) (hx : 0 < x) :
    G n (cdf (law n) x) = cut n x := by
  let g := (Ioi x).indicator (fun t : ℝ => (t-n)/Real.sqrt n)
  have hm : Measurable g := ((measurable_id.sub measurable_const).div_const _).indicator measurableSet_Ioi
  have he : (∫ u, g (quantile (law n) u) ∂unitM) = cut n x := by
    rw [← integral_map (quantile_meas _).aemeasurable hm.aestronglyMeasurable,(quantile_mp _).map_eq]
    rw [← integral_cut hn hx, ← integral_indicator measurableSet_Ioi]
  rw [G,← integral_indicator measurableSet_Ioi,← he]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ u ∂unitM,u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with u hu
  have ee : cdf (law n) x < u ↔ x < quantile (law n) u := by
    rw [← not_le, ← not_le, quantile_le hu]
  simp only [indicator,g,mem_Ioi,ee]

theorem G_int (hn : 0 < n) :
    Integrable (fun u => (quantile (law n) u - n) / Real.sqrt n) unitM := by
  haveI : IsProbabilityMeasure unitM := ⟨by simp [unitM,Real.volume_Ioo]⟩
  have hi : Integrable id (law n) := by
    simpa [id] using raw_int (by positivity : (0:ℝ)<n) 1
  have h := ((quantile_mp _).integrable_comp measurable_id.aestronglyMeasurable).mpr hi
  exact (h.sub (integrable_const _)).div_const _

theorem G_left (hn : 0 < n) (hp : p ≤ q) (hq : q ≤ cdf (law n) n) :
    G n p ≤ G n q := by
  rw [G,G,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  apply integral_mono_ae ((G_int hn).indicator measurableSet_Ioi) ((G_int hn).indicator measurableSet_Ioi)
  filter_upwards [show ∀ᵐ u ∂unitM,u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with u hu
  by_cases h : q < u
  · simp only [indicator_of_mem (show u ∈ Ioi p from hp.trans_lt h),
      indicator_of_mem (show u ∈ Ioi q from h),le_refl]
  have h' := (quantile_le hu _).mpr ((le_of_not_gt h).trans hq)
  rw [indicator_of_not_mem (show u ∉ Ioi q from h)]
  by_cases he : p < u
  · rw [indicator_of_mem (show u ∈ Ioi p from he)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (Real.sqrt_nonneg _)
  rw [indicator_of_not_mem (show u ∉ Ioi p from he)]

theorem G_peak (hn : 0 < n) (p : ℝ) : G n p ≤ G n (cdf (law n) n) := by
  rcases le_total p (cdf (law n) n) with h|h
  · exact G_left hn h le_rfl
  rw [G,G,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  apply integral_mono_ae ((G_int hn).indicator measurableSet_Ioi) ((G_int hn).indicator measurableSet_Ioi)
  filter_upwards [show ∀ᵐ u ∂unitM,u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with u hu
  by_cases h' : p < u
  · simp only [indicator_of_mem (show u ∈ Ioi p from h'),
      indicator_of_mem (show u ∈ Ioi (cdf (law n) n) from h.trans_lt h'),le_refl]
  rw [indicator_of_not_mem (show u ∉ Ioi p from h')]
  by_cases hq : cdf (law n) n < u
  · rw [indicator_of_mem (show u ∈ Ioi (cdf (law n) n) from hq)]
    have hl := lt_of_not_ge (fun he => hq.not_le ((quantile_le hu _).mp he))
    exact div_nonneg (sub_nonneg.mpr hl.le) (Real.sqrt_nonneg _)
  rw [indicator_of_not_mem (show u ∉ Ioi (cdf (law n) n) from hq)]

end Planar.Z9G