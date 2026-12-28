import OKStrict

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F : ℝ → ℝ} {A : ℝ → Set (ℝ×ℝ)}

theorem wpos (hs : 0<1+2*s) : ∀ᵐ z ∂LB.unit.prod (ν s), 0 < W s z := by
  letI := ν_prob hs
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae,
    Measure.quasiMeasurePreserving_snd.ae (Z_pos hs)] with z hr ht
  exact mul_pos (mul_pos (by norm_num) hr.1) ht

theorem weighted (hs : 0<1+2*s) (hf : FG.QuantileData (LB.unit.prod (ν s)) (W s) A F)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hh : cutoff (LB.unit.prod (ν s)) (W s) ≤ (1+c)/2) :
    ∃ p, p ∈ Icc (0:ℝ) 1 ∧
      (∫ t, |1-p*W s t| ∂LB.unit.prod (ν s)) = F c + c*(1-p) := by
  letI := ν_prob hs
  obtain ⟨v,hv,he⟩ := split_hi hf hc (W_meas s) ((wpos hs).mono fun _ h => h.le)
    (W_atomless hs 1) hh
  have hv' := zero_lt_one.trans_le hv
  refine ⟨1/v,⟨by positivity,(div_le_one hv').mpr hv⟩,?_⟩
  have hi : Integrable (fun t => 1-1/v*W s t) (LB.unit.prod (ν s)) :=
    (integrable_const _).sub (hf.int.const_mul _)
  have ha : (∫ t, |1-1/v*W s t| - c*(1-1/v*W s t) ∂LB.unit.prod (ν s)) = F c := by
    rw [← mul_one (F c), ← tilt_affine hf (Ioo_subset_Icc_self hc) 1 (1/v)]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [one_div,inv_mul_eq_div]
    by_cases h : t∈A c
    · rw [tilt_on h,abs_of_pos (sub_pos.mpr ((div_lt_one hv').mpr (ht.1 h)))]
      ring
    rw [tilt_off h,abs_of_neg (sub_neg.mpr ((one_lt_div hv').mpr (ht.2 h)))]
    ring
  rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) (hf.int.const_mul _),integral_const_mul,W_mass hs] at ha
  simp [Measure.real] at ha ⊢
  linarith only [ha]

theorem weighted_one (hs : 0<1+2*s) (hf : FG.QuantileData (LB.unit.prod (ν s)) (W s) A F)
    (hc : c∈Ioo (-1:ℝ) 1) (he : cutoff (LB.unit.prod (ν s)) (W s) = (1+c)/2) :
    (∫ t, |1-1*W s t| ∂LB.unit.prod (ν s)) = F c + c*(1-1) := by
  letI := ν_prob hs
  let B := {x | W s x < 1}
  obtain ⟨v,hv,ha⟩ := split_hi hf hc (W_meas s) ((wpos hs).mono fun _ h => h.le)
    (W_atomless hs 1) he.le
  have hm : MeasurableSet B := measurableSet_lt (W_meas s) measurable_const
  have hc' := Ioo_subset_Icc_self hc
  have hi : Integrable (fun x => (A c).indicator (W s) x - B.indicator (W s) x) (LB.unit.prod (ν s)) :=
    (hf.int.indicator (hf.meas _ hc')).sub (hf.int.indicator hm)
  have hi' : ∀ᵐ x ∂LB.unit.prod (ν s), 0 ≤ (A c).indicator (W s) x - B.indicator (W s) x := by
    filter_upwards [wpos hs,ha] with x hx h₁
    by_cases ha' : x∈A c
    · by_cases hb : x∈B <;> simp [ha',hb,hx.le]
    have hb : x∉B := not_lt.mpr (hv.trans (h₁.2 ha').le)
    simp [ha',hb]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hi' hi).mp (by
    rw [integral_sub (hf.int.indicator (hf.meas _ hc')) (hf.int.indicator hm),
      integral_indicator hm,integral_indicator (hf.meas _ hc'),hf.bias _ hc']
    exact sub_eq_zero.mpr he.symm)
  have h₁ : (∫ t, |1-1*W s t| - c*(1-1*W s t) ∂LB.unit.prod (ν s)) = F c := by
    rw [← mul_one (F c),← tilt_affine hf hc' 1 1]
    apply integral_congr_ae
    filter_upwards [hz,ha,wpos hs] with x h₀ h₂ h₃
    rw [one_mul]
    by_cases h : x∈A c
    · have hb : x∈B := by
        by_contra h'
        rw [indicator_of_mem h,indicator_of_not_mem h',sub_zero] at h₀
        exact h₃.ne' h₀
      rw [tilt_on h,abs_of_pos (sub_pos.mpr hb)]
      ring
    rw [tilt_off h,abs_of_neg (sub_neg.mpr (hv.trans_lt (h₂.2 h)))]
    ring
  have hi : Integrable (fun t => 1-1*W s t) (LB.unit.prod (ν s)) :=
    (integrable_const _).sub (hf.int.const_mul _)
  rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul,
    integral_sub (integrable_const _) (hf.int.const_mul _),integral_const_mul,W_mass hs] at h₁
  simpa [Measure.real] using h₁


end Planar.OK
