import PlaneDensity

/-! # Two-sided logarithmic curvature for genuine planar densities

The change of variables is affine, and the identities are obtained on
open neighborhoods even at α = 1. Equality at any point of [1,1+s)
forces the zero-parameter radius and an affine logarithm on α < 1+s. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry

variable {g f : Plane → ℝ} {s α q : ℝ}

theorem Shape.P_pos (h : Shape g) (hq : 0 < q) : 0 < P (heightLaw g) q := by
  letI := h.height_prob
  have hi := (h.profile.regular hq).1
  have hp : ∀ᵐ x ∂heightLaw g, 0 < x^(q-1) :=
    h.height_support.mono (fun _ hx => Real.rpow_pos_of_pos hx.1 _)
  apply mul_pos (by positivity : 0 < q*(q+1)/2)
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi).mpr
  have hfull : Function.support (fun t : ℝ => t^(q-1)) =ᵐ[heightLaw g] univ := by
    filter_upwards [hp] with t ht
    exact propext ⟨fun _ => mem_univ t, fun _ => ht.ne'⟩
  rw [measure_congr hfull, measure_univ]
  exact zero_lt_one

theorem SDensity.LF_pos (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    0 < LF s f α := by
  rw [h.LF_eq hs]
  have h₁ := h.area_pos hs
  have h₂ := h.peak_pos hs
  exact mul_pos (by positivity) ((h.toShape_spec hs).P_pos (qOf_pos hs hα))

theorem SDensity.LF_log_full (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    Real.log (LF s f α) = Real.log (2*s^2 * area (positive f)) +
      (1-α)*Real.log (peakValue f) + Real.log (P (heightLaw (toShape s f)) (qOf s α)) := by
  have hp := (h.toShape_spec hs).P_pos (qOf_pos hs hα)
  have hz : 0 < 2*s^2 * area (positive f) := mul_pos (by positivity) (h.area_pos hs)
  have hm := Real.rpow_pos_of_pos (h.peak_pos hs) (1-α)
  rw [h.LF_eq hs, Real.log_mul (mul_pos hz hm).ne' hp.ne', Real.log_mul hz.ne' hm.ne',
    Real.log_rpow (h.peak_pos hs)]

private lemma d_qOf (s α : ℝ) : HasDerivAt (qOf s) (-1/s) α :=
  (((hasDerivAt_id' α).const_sub 1).div_const s).const_add 1

theorem SDensity.LF_slope (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    deriv (fun t => Real.log (LF s f t)) α =
      (-1) * Real.log (peakValue f) +
      deriv (fun v => Real.log (P (heightLaw (toShape s f)) v)) (qOf s α) * (-1/s) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have hq := qOf_pos hs hα
  have hh := ((hg.profile.regular hq).2.1.hasDerivAt.log (hg.P_pos hq).ne').differentiableAt
  have he : (fun t => Real.log (LF s f t)) =ᶠ[𝓝 α] fun t =>
      Real.log (2*s^2 * area (positive f)) + (1-t)*Real.log (peakValue f) +
      Real.log (P (heightLaw (toShape s f)) (qOf s t)) := by
    filter_upwards [gt_mem_nhds hα] with t ht
    exact h.LF_log_full hs ht
  have h₀ := (((hasDerivAt_id' α).const_sub 1).mul_const (Real.log (peakValue f))).const_add
    (Real.log (2*s^2 * area (positive f)))
  exact (h₀.add (hh.hasDerivAt.comp α (d_qOf s α))).congr_of_eventuallyEq he |>.deriv

theorem SDensity.LF_second (h : SDensity s f) (hs : 0 < s)
    (hα : α ∈ Ico (1:ℝ) (1+s)) :
    deriv (deriv (fun t => Real.log (LF s f t))) α =
      (-Delta.detAt (P (heightLaw (toShape s f))) (qOf s α) /
        (P (heightLaw (toShape s f)) (qOf s α))^2) * (-1/s)^2 := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have hq := qOf_mem hs hα
  have he : deriv (fun t => Real.log (LF s f t)) =ᶠ[𝓝 α] fun t =>
      (-1) * Real.log (peakValue f) +
      deriv (fun v => Real.log (P (heightLaw (toShape s f)) v)) (qOf s t) * (-1/s) := by
    filter_upwards [gt_mem_nhds hα.2] with t ht
    exact h.LF_slope hs ht
  have h₂ := log_second (f := P (heightLaw (toShape s f))) (q := qOf s α)
    ((eventually_gt_nhds hq.1).mono fun _ hv => (hg.profile.regular hv).2.1)
    (hg.profile.regular hq.1).2.2 (hg.P_pos hq.1)
  have hd := (((h₂.comp α (d_qOf s α)).mul_const (-1/s)).const_add
    ((-1)*Real.log (peakValue f))).congr_of_eventuallyEq he
  rw [hd.deriv, mul_assoc, ← sq]

theorem Shape.flat_iff (h : Shape g) (hq : q ∈ Ioc (0:ℝ) 1) :
    Delta.detAt (P (heightLaw g)) q = 0 ↔
      ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-t := by
  letI := h.height_prob
  have hsharp := (h.profile.sharp hq.1 hq.2).2
  constructor
  · intro he
    have hm := (h.profile.log_second_zero_iff hq.1 hq.2).mp (by
      rw [h.profile.log_second_eq hq.1 hq.2, he, neg_zero, zero_div])
    rw [hm] at hsharp
    simpa only [sub_zero, one_mul] using hsharp.mp (by simp [he, Delta.sharpR])
  · intro he
    have hm : mStar (radius g) q = 0 := by
      have hzero : (∫ t in Ioo (0:ℝ) 1, t^(q-2)*(radius g t - 1 + t)) =
          ∫ _ in Ioo (0:ℝ) 1, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp
        rw [he t ht]
        ring
      rw [mStar, hzero, integral_zero, mul_zero]
    rw [hm] at hsharp
    simpa [Delta.sharpR] using hsharp.mpr (by simpa only [sub_zero, one_mul] using he)

theorem SDensity.LF_second_zero_iff (h : SDensity s f) (hs : 0 < s)
    (hα : α ∈ Ico (1:ℝ) (1+s)) :
    deriv (deriv (fun t => Real.log (LF s f t))) α = 0 ↔
      ∀ t ∈ Ioo (0:ℝ) 1, radius (toShape s f) t = 1-t := by
  have hg := h.toShape_spec hs
  have hq := qOf_mem hs hα
  rw [h.LF_second hs hα, mul_eq_zero, or_iff_left (pow_ne_zero 2
    (div_ne_zero (by norm_num) hs.ne')), div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 (hg.P_pos hq.1).ne'), neg_eq_zero]
  exact hg.flat_iff hq

theorem SDensity.LF_second_strict (h : SDensity s f) (hs : 0 < s)
    (hα : α ∈ Ico (1:ℝ) (1+s))
    (hne : ¬∀ t ∈ Ioo (0:ℝ) 1, radius (toShape s f) t = 1-t) :
    deriv (deriv (fun t => Real.log (LF s f t))) α < 0 := by
  apply lt_of_le_of_ne _ (mt (h.LF_second_zero_iff hs hα).mp hne)
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have hq := qOf_mem hs hα
  have hd := (hg.profile.estimates hq.1 hq.2).logConcavity
  rw [h.LF_second hs hα]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _)) (sq_nonneg _)

theorem SDensity.LF_affine (h : SDensity s f) (hs : 0 < s)
    (hflat : ∀ t ∈ Ioo (0:ℝ) 1, radius (toShape s f) t = 1-t) (hα : α < 1+s) :
    Real.log (LF s f α) = Real.log (2*s^2 * area (positive f)) +
      (1-α)*Real.log (peakValue f) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have he := (hg.flat_iff (q := 1) ⟨zero_lt_one, le_rfl⟩).mpr hflat
  have hm := (hg.profile.log_second_zero_iff zero_lt_one le_rfl).mp (by
    rw [hg.profile.log_second_eq zero_lt_one le_rfl, he, neg_zero, zero_div])
  have hp := (hg.profile.all_exponents zero_lt_one le_rfl
    (by simp [he, hm, Delta.sharpR]) _ (qOf_pos hs hα)).2.1
  rw [h.LF_log_full hs hα, hp, hm]
  simp [Delta.U]

end Planar.Geometry
