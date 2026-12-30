import Z8ABox
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ} {x y z a b p q t u v : ℝ}

open ProbabilityTheory JA

def law (f : Space n → ℝ) : Measure ℝ := (sampling f).map (QC.standardized f)

theorem std_meas (h : Law 0 f) : Measurable (QC.standardized f) :=
  ((CX.info_meas h).sub measurable_const).div_const _

theorem prob (h : Law 0 f) : IsProbabilityMeasure (law f) := by
  letI := h.sampling_prob
  exact isProbabilityMeasure_map (std_meas h).aemeasurable

theorem cdf_eq (h : Law 0 f) (x : ℝ) : cdf (law f) x = QC.cdf f x := by
  letI := prob h
  rw [cdf_eq_real,law,map_measureReal_apply (std_meas h) measurableSet_Iic]
  rfl

theorem qle (h : Law 0 f) (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    quantile (law f) u ≤ x ↔ u ≤ QC.cdf f x := by
  rw [quantile_le hu,cdf_eq h]

theorem interpolate (h : Law 0 f) (hv : 0 < BL.variance f)
    (hp : 0 < p) (hp' : p ≤ QC.cdf f x) (hq : 0 < q) (hq' : q ≤ QC.cdf f y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    Real.exp (a * Real.log p + b * Real.log q) ≤ QC.cdf f (a*x+b*y) := by
  rw [Real.exp_add,mul_comm a (Real.log p),mul_comm b (Real.log q),
    ← Real.rpow_def_of_pos hp,← Real.rpow_def_of_pos hq]
  exact (mul_le_mul (Real.rpow_le_rpow hp.le hp' ha.le)
    (Real.rpow_le_rpow hq.le hq' hb.le) (Real.rpow_nonneg hq.le _)
    (Real.rpow_nonneg (hp.trans_le hp').le _)).trans (mix h hv ha hb hab x y)

theorem rank (h : Law 0 f) (hv : 0 < BL.variance f)
    (hp : 0 < p) (hp' : p ≤ QC.cdf f t) (hu : p < u) (huv : u ≤ v) (hv' : v < 1) :
    (quantile (law f) u - t) * (Real.log v - Real.log p) ≤
    (quantile (law f) v - t) * (Real.log u - Real.log p) := by
  rcases huv.eq_or_lt with he|huv
  · rw [he]
  have up := hp.trans hu
  have vp := up.trans huv
  have lp := Real.log_lt_log hp hu
  have lv := Real.log_lt_log up huv
  have dv := sub_pos.mpr (lp.trans lv)
  let a := (Real.log v - Real.log u)/(Real.log v - Real.log p)
  let b := (Real.log u - Real.log p)/(Real.log v - Real.log p)
  have ha : 0 < a := div_pos (sub_pos.mpr lv) dv
  have hb : 0 < b := div_pos (sub_pos.mpr lp) dv
  have he : a+b=1 := by
    unfold a b
    rw [← add_div,sub_add_sub_cancel,div_self dv.ne']
  have hs := interpolate h hv hp hp' vp ((qle h ⟨vp,hv'⟩ _).mp le_rfl) ha hb he
  have hx : a * Real.log p + b * Real.log v = Real.log u := by
    unfold a b
    field_simp
    ring
  rw [hx,Real.exp_log up,← qle h ⟨up,huv.trans hv'⟩] at hs
  unfold a b at hs
  field_simp at hs
  linarith only [(le_div_iff₀ dv).mp hs]

end Planar.Z8A
