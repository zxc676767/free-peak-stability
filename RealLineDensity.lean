import RealLineLaw
import Mathlib.MeasureTheory.Function.EssSup

/-! Recovery of the original one-dimensional functional for all
exponents, using the height law normalized over its positive support. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.RealLine

variable {g f : ℝ → ℝ} {s α q : ℝ}

theorem Shape.regular (h : Shape g) (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) (heightLaw g) ∧
    DifferentiableAt ℝ (Line.P (heightLaw g)) q ∧
    DifferentiableAt ℝ (deriv (Line.P (heightLaw g))) q := by
  letI := h.height_prob
  have hd := h.radius_spec
  exact Line.line_regularity h.height_support hd.concave hd.initial hd.terminal hd.upper
    (fun _ ht => h.height_tail ht.1) hq

theorem Shape.moment_integrable (h : Shape g) (hq : 0 < q) :
    IntegrableOn (fun x => (g x)^(q-1)) (positive g) := by
  letI := h.height_prob
  have hi := (h.regular hq).1
  have hm : Measurable (fun t : ℝ => t^(q-1)) := measurable_id.pow_const _
  rw [heightLaw, integrable_map_measure hm.aestronglyMeasurable h.usc.measurable.aemeasurable,
    uniformPositive, integrable_smul_measure (ENNReal.inv_ne_zero.mpr h.volume_positive.2.ne)
      (ENNReal.inv_ne_top.mpr h.volume_positive.1.ne')] at hi
  exact hi

def qOf (s α : ℝ) := 1 + (1-α)/s

theorem qOf_pos (hs : 0 < s) (hα : α < 1+s) : 0 < qOf s α := by
  unfold qOf
  have h : -1 < (1-α)/s := (lt_div_iff₀ hs).mpr (by linarith)
  linarith

/-- Original functional in dimension one, with the integral restricted
to the positive support even at exponent zero. -/
def LF (s : ℝ) (f : ℝ → ℝ) (α : ℝ) :=
  (1-α+s) * (∫ x in positive f, (f x)^(1-α))

theorem SDensity.exponent_identity (h : SDensity s f) (hs : 0 < s) (α : ℝ) (x : ℝ) :
    (f x)^(1-α) = (peakValue f)^(1-α) * (toShape s f x)^(qOf s α - 1) := by
  have hp := h.peak_pos hs
  have he : qOf s α - 1 = (1/s)*(1-α) := by unfold qOf; ring
  rw [he, Real.rpow_mul ((h.toShape_spec hs).nonneg x), h.toShape_pow hs,
    Real.div_rpow (h.nonneg x) hp.le]
  exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp (1-α)).ne').symm

theorem SDensity.power_integrable (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    IntegrableOn (fun x => (f x)^(1-α)) (positive f) := by
  simp_rw [h.exponent_identity hs α, ← h.toShape_support hs]
  exact ((h.toShape_spec hs).moment_integrable (qOf_pos hs hα)).const_mul _

theorem SDensity.LF_eq (h : SDensity s f) (hs : 0 < s) (α : ℝ) :
    LF s f α = s * length (positive f) * (peakValue f)^(1-α) *
      Line.P (heightLaw (toShape s f)) (qOf s α) := by
  have he : (∫ x in positive f, (f x)^(1-α)) =
      (peakValue f)^(1-α) * ∫ x in positive f, (toShape s f x)^(qOf s α - 1) := by
    simp_rw [h.exponent_identity hs α]
    rw [integral_const_mul]
  rw [LF, he, (h.toShape_spec hs).P_eq, h.toShape_support hs]
  have ha := h.length_pos hs
  unfold qOf
  field_simp
  ring

theorem Shape.P_pos (h : Shape g) (hq : 0 < q) : 0 < Line.P (heightLaw g) q := by
  letI := h.height_prob
  have hi := (h.regular hq).1
  have hp : ∀ᵐ x ∂heightLaw g, 0 < x^(q-1) :=
    h.height_support.mono (fun _ hx => Real.rpow_pos_of_pos hx.1 _)
  apply mul_pos hq
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi).mpr
  have hfull : Function.support (fun t : ℝ => t^(q-1)) =ᵐ[heightLaw g] univ := by
    filter_upwards [hp] with t ht
    exact propext ⟨fun _ => mem_univ t, fun _ => ht.ne'⟩
  rw [measure_congr hfull, measure_univ]
  exact zero_lt_one

theorem SDensity.LF_pos (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    0 < LF s f α := by
  rw [h.LF_eq hs]
  have h₁ := h.length_pos hs
  have h₂ := h.peak_pos hs
  exact mul_pos (by positivity) ((h.toShape_spec hs).P_pos (qOf_pos hs hα))

theorem SDensity.LF_log_full (h : SDensity s f) (hs : 0 < s) (hα : α < 1+s) :
    Real.log (LF s f α) = Real.log (s * length (positive f)) +
      (1-α)*Real.log (peakValue f) + Real.log (Line.P (heightLaw (toShape s f)) (qOf s α)) := by
  have hp := (h.toShape_spec hs).P_pos (qOf_pos hs hα)
  have hz : 0 < s * length (positive f) := mul_pos (by positivity) (h.length_pos hs)
  have hm := Real.rpow_pos_of_pos (h.peak_pos hs) (1-α)
  rw [h.LF_eq hs, Real.log_mul (mul_pos hz hm).ne' hp.ne', Real.log_mul hz.ne' hm.ne',
    Real.log_rpow (h.peak_pos hs)]

theorem SDensity.LF_concave_of_line (h : SDensity s f) (hs : 0 < s)
    (hline : ∀ {D : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν],
      (∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1) →
      ConcaveOn ℝ (Icc (0:ℝ) 1) D → D 0 = 1 → 0 ≤ D 1 →
      (∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1) →
      (∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t) →
      ConcaveOn ℝ (Ioi (0:ℝ)) (fun v => Real.log (Line.P ν v))) :
    ConcaveOn ℝ (Iio (1+s)) (fun α => Real.log (LF s f α)) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have hd := hg.radius_spec
  have hl := hline hg.height_support hd.concave hd.initial hd.terminal hd.upper
    (fun _ ht => hg.height_tail ht.1)
  refine ⟨convex_Iio _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Iio (1+s)) hx hy ha hb hab
  have he := hl.2 (show qOf s x ∈ Ioi (0:ℝ) from qOf_pos hs hx)
    (show qOf s y ∈ Ioi (0:ℝ) from qOf_pos hs hy) ha hb hab
  have eq : qOf s (a*x + b*y) = a*qOf s x + b*qOf s y := by
    unfold qOf
    field_simp
    linear_combination -(s+1)*hab
  simp only [smul_eq_mul] at he hxy ⊢
  rw [h.LF_log_full hs hx, h.LF_log_full hs hy, h.LF_log_full hs hxy, eq]
  linarith only [he, congrArg (fun t => t * (Real.log (s * length (positive f)) +
    Real.log (peakValue f))) hab]

theorem SDensity.above_pos (h : SDensity s f) (hs : 0 < s)
    {a : ℝ} (ha : a < peakValue f) : 0 < volume {x | a < f x} := by
  have hM := h.peak_pos hs
  obtain ⟨u,hu,hU⟩ := exists_between (max_lt ha hM)
  have hu0 := (le_max_right _ _).trans_lt hu
  have hua := (le_max_left _ _).trans_lt hu
  let t := u^s / (peakValue f)^s
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hM _)
  have ht1 : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hM _)).mpr
    (Real.rpow_lt_rpow hu0.le hU hs)
  have g := h.toShape_spec hs
  have hconc := g.radius_spec.concave.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr ht1.le) ht.le (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g.radius_spec.initial] at hconc
  have hr : 0 < radius (toShape s f) t := by
    linarith only [hconc,ht1,mul_nonneg ht.le g.radius_spec.terminal]
  have hb : 0 < length (slice (toShape s f) t) := by
    rw [g.slice_length ht.le]
    exact mul_pos hr g.pos
  rw [slice_pos _ ht] at hb
  have hm : 0 < volume (level (toShape s f) t) := by
    by_contra! he
    simp [length,Measure.real,nonpos_iff_eq_zero.mp he] at hb
  refine hm.trans_le (measure_mono ?_)
  intro x hx
  change u^s / (peakValue f)^s ≤ (f x)^s / (peakValue f)^s at hx
  have hu' := (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hM s)).mp hx
  exact hua.trans_le (le_of_not_gt fun hxu =>
    (Real.rpow_lt_rpow (h.nonneg x) hxu hs).not_le hu')

theorem SDensity.peak_essential (h : SDensity s f) (hs : 0 < s) :
    essSup f volume = peakValue f := by
  rw [essSup_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_,?_⟩
  · obtain ⟨z,_,hm⟩ := h.peak hs
    change volume {x | peakValue f < f x} = 0
    have he : {x | peakValue f < f x} = ∅ := by
      ext x
      simp [peakValue_eq hm,not_lt.mpr (hm x)]
    rw [he,measure_empty]
  · exact fun _ ha => le_of_not_gt fun ht => (h.above_pos hs ht).ne' ha

end Planar.RealLine
