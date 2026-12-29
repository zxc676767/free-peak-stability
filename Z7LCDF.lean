import Z7LRate
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000

open QC (Phi)
attribute [local instance] uprob
variable {P Q : Measure ℝ} {a b c x y δ u : ℝ} {n : ℕ}

theorem price_formula (hb : 0 < b) (hxy : x ≤ y) :
    price (centeredQ (law b) b) x y =
      b * (cdf (law (b+1)) (y+b) - cdf (law (b+1)) (x+b)) := by
  let g := fun t => (t-b)*ramp (x+b) (y+b) t
  have hg : Measurable g := (measurable_id.sub measurable_const).mul (ramp_meas _ _)
  have he (t) : ramp x y (t-b) = ramp (x+b) (y+b) t := by
    unfold ramp
    rw [show t-b-x=t-(x+b) by ring,show t-b-y=t-(y+b) by ring]
  unfold price centeredQ
  simp_rw [he]
  change (∫ t, g (quantile (law b) t) ∂unitM) = _
  rw [← integral_map (quantile_meas _).aemeasurable hg.aestronglyMeasurable,
    (quantile_mp _).map_eq]
  exact ramp_bias hb (add_le_add_right hxy b)

theorem price_bound (hn : 0 < n) (hxy : x ≤ y)
    (h : price (centeredQ (law n) n) x y ≤ δ) :
    Phi (y/Real.sqrt n) - Phi (x/Real.sqrt n) ≤ 2*(L/Real.sqrt n) + δ/n := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [price_formula hp hxy,mul_comm,← le_div_iff₀ hp] at h
  linarith only [(abs_le.mp (normal_step hn y)).1,(abs_le.mp (normal_step hn x)).2,h]

theorem bound_q (hn : 0 < n) (h : Pair (centeredQ (law n) n) (centeredQ Q b))
    (hu : u ∈ Ioo (0:ℝ) 1) :
    |Phi (centeredQ Q b u / Real.sqrt n)-u| ≤
      3*(L/Real.sqrt n) + (second (centeredQ (law n) n)-second (centeredQ Q b))/n := by
  let X := centeredQ (law n) n
  let Y := centeredQ Q b
  have hq : |Phi (X u / Real.sqrt n)-u| ≤ L / Real.sqrt n := by
    apply (qapprox hn hu).trans
    have hk := TG.K_pos
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold L
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hm {z w : ℝ} (hz : z ≤ w) := QS.Phi_inc.monotone
    (div_le_div_of_nonneg_right hz (Real.sqrt_nonneg (n:ℝ)))
  change |Phi (Y u / Real.sqrt n)-u| ≤ 3*(L/Real.sqrt n) + (second X-second Y)/n
  have hh : |Phi (Y u / Real.sqrt n)-Phi (X u / Real.sqrt n)| ≤
      2*(L/Real.sqrt n)+(second X-second Y)/n := by
    rcases le_total (X u) (Y u) with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm e))]
      exact price_bound hn e (h.high hu e le_rfl le_rfl)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm e))]
    exact price_bound hn e (h.low hu e le_rfl le_rfl)
  exact (abs_sub_le _ (Phi (X u / Real.sqrt n)) _).trans ((add_le_add hh hq).trans_eq (by ring))

theorem bound_cdf (hn : 0 < n) (h : Pair (centeredQ (law n) n) (centeredQ Q b))
    (he : second (centeredQ Q b) ≤ second (centeredQ (law n) n)) (t : ℝ) :
    |cdf Q (t+b) - Phi (t/Real.sqrt n)| ≤
      3*(L/Real.sqrt n) + (second (centeredQ (law n) n)-second (centeredQ Q b))/n := by
  let r := 3*(L/Real.sqrt n) + (second (centeredQ (law n) n)-second (centeredQ Q b))/n
  have hr : 0 ≤ r := add_nonneg (by have := Lpos; positivity)
    (div_nonneg (sub_nonneg.mpr he) (by positivity))
  have hm {z w : ℝ} (hz : z ≤ w) := QS.Phi_inc.monotone
    (div_le_div_of_nonneg_right hz (Real.sqrt_nonneg (n:ℝ)))
  have hc := QC.Phi_bounds (t/Real.sqrt n)
  apply abs_le.mpr
  constructor
  · change -r ≤ _
    apply le_of_not_gt
    intro l
    obtain ⟨p,hp,hq⟩ := exists_between (show cdf Q (t+b) < Phi (t/Real.sqrt n)-r by linarith)
    have hu : p ∈ Ioo (0:ℝ) 1 := ⟨(cdf_nonneg _ _).trans_lt hp,hq.trans_le ((sub_le_self _ hr).trans hc.2)⟩
    have hy : t ≤ centeredQ Q b p := by
      unfold centeredQ
      exact le_sub_iff_add_le.mpr (le_of_not_gt fun ll =>
        hp.not_le ((quantile_le hu _).mp ll.le))
    have hv : |Phi (centeredQ Q b p / Real.sqrt n)-p| ≤ r := bound_q hn h hu
    linarith only [hm hy,hq,(abs_le.mp hv).2]
  change _ ≤ r
  apply le_of_not_gt
  intro l
  obtain ⟨p,hp,hq⟩ := exists_between (show Phi (t/Real.sqrt n)+r < cdf Q (t+b) by linarith)
  have hu : p ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt (hc.1.trans (le_add_of_nonneg_right hr)) hp,hq.trans_le (cdf_le_one _ _)⟩
  have hy : centeredQ Q b p ≤ t := sub_le_iff_le_add.mpr ((quantile_le hu _).mpr hq.le)
  have hv : |Phi (centeredQ Q b p / Real.sqrt n)-p| ≤ r := bound_q hn h hu
  linarith only [hm hy,hp,(abs_le.mp hv).1]

end Planar.Z7
