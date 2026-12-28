import NDCompact

/-! Convex interpolation of superlevels and positivity via dilation about
a mode. The peak may lie on the boundary of the positive set. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension Ref
variable {n : ℕ} {s x y z a b : ℝ} {f : Space n → ℝ}

theorem Law.info_cost (h : Law s f) :
    ConvexOn ℝ (positive f) (fun u => T s (information f u)) := by
  refine ⟨h.support_convex,?_⟩
  intro u hu v hv a b ha hb he
  have e (w : Space n) (hw : w ∈ positive f) :
      T s (information f w) = T s (Real.log (M f)) +
      Real.exp (-s*Real.log (M f)) * T s (-Real.log (f w)) := by
    rw [information,Real.log_div h.M_eq.1.ne' (show 0 < f w from hw).ne',
      sub_eq_add_neg,T_add]
  simp only [smul_eq_mul]
  rw [e u hu,e v hv,e _ (h.support_convex hu hv ha hb he)]
  have hl := h.cost.2 hu hv ha hb he
  simp only [smul_eq_mul] at hl
  linarith only [congrArg (fun r => r*T s (Real.log (M f))) he,
    mul_le_mul_of_nonneg_left hl (Real.exp_pos (-s*Real.log (M f))).le]

theorem Law.level_iff (h : Law s f) {u : Space n} :
    u ∈ level f y ↔ u ∈ positive f ∧ information f u ≤ y := by
  have hp := mul_pos h.M_eq.1 (Real.exp_pos (-y))
  have e (hu : 0 < f u) : M f * Real.exp (-y) ≤ f u ↔ information f u ≤ y := by
    rw [← Real.log_le_log_iff hp hu,Real.log_mul h.M_eq.1.ne' (Real.exp_pos _).ne',
      Real.log_exp,information,Real.log_div h.M_eq.1.ne' hu.ne']
    constructor <;> intro h' <;> linarith
  exact ⟨fun hu => ⟨hp.trans_le hu,(e (hp.trans_le hu)).mp hu⟩,
    fun hu => (e hu.1).mpr hu.2⟩

theorem Law.level_mix (h : Law s f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : a*T s x + b*T s y = T s z) :
    ∀ u ∈ level f x, ∀ v ∈ level f y, a • u + b • v ∈ level f z := by
  intro u hu v hv
  obtain ⟨hu,hx⟩ := h.level_iff.mp hu
  obtain ⟨hv,hy⟩ := h.level_iff.mp hv
  have hh := h.info_cost.2 hu hv ha hb hab
  simp only [smul_eq_mul] at hh
  refine h.level_iff.mpr ⟨h.support_convex hu hv ha hb hab, (T_strict s).le_iff_le.mp ?_⟩
  rw [← he]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left ((T_strict s).monotone hx) ha)
    (mul_le_mul_of_nonneg_left ((T_strict s).monotone hy) hb))

theorem Law.vol_ratio (h : Law s f) (hx : 0 < x) (hxy : x < y) :
    (T s x / T s y)^n * volume.real (level f y) ≤ volume.real (level f x) := by
  obtain ⟨w,hw⟩ := h.attained
  have hw' : w ∈ level f 0 := by simp [level,hw]
  have hy := T_pos s (hx.trans hxy)
  have ha := (div_pos (T_pos s hx) hy).le
  have hb := sub_nonneg.mpr ((div_le_one hy).mpr ((T_strict s hxy).le))
  have hi : dilate (level f y) w (T s x / T s y) ⊆ level f x := by
    rintro _ ⟨u,hu,rfl⟩
    exact h.level_mix ha hb (by ring) (by rw [T_zero,mul_zero,add_zero,div_mul_cancel₀ _ hy.ne'])
      u hu w hw'
  have hm := measureReal_mono (μ:=volume) hi (h.level_compact x).measure_lt_top.ne
  change area (dilate (level f y) w (T s x / T s y)) ≤ _ at hm
  rw [area_dilate _ _ ha] at hm
  exact hm

theorem Law.vol_pos (h : Law s f) (hy : 0 < y) : 0 < volume.real (level f y) := by
  obtain ⟨c,hc,hp⟩ := h.some_level
  let t := max (y+1) (Real.log (M f / c))
  have ht : y < t := lt_of_lt_of_le (by linarith : y < y+1) (le_max_left _ _)
  have he : M f * Real.exp (-t) ≤ c := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm c,
      ← div_le_iff₀ hc,← Real.log_le_log_iff (div_pos h.M_eq.1 hc) (Real.exp_pos _),
      Real.log_exp]
    exact le_max_right _ _
  have hv : 0 < volume (level f t) := hp.trans_le
    (measure_mono (show {x | c ≤ f x} ⊆ level f t from fun _ hx => he.trans hx))
  have hv' : 0 < volume.real (level f t) :=
    ENNReal.toReal_pos hv.ne' (h.level_compact t).measure_lt_top.ne
  exact lt_of_lt_of_le (mul_pos (pow_pos (div_pos (T_pos s hy)
    (T_pos s (hy.trans ht))) _) hv') (h.vol_ratio hy ht)

end Planar.ND