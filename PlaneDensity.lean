import PlaneReverse
import PlaneRadius
import LogConcavity

/-! # Planar geometric moment and the negative-power extension

For any upper semicontinuous s-concave density with s > 0, use the
normalized shape (f/M)^s. Its actual height distribution is admissible,
and its normalized moment differs from the original functional by a
factor with affine logarithm. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Geometry

variable {g f : Plane → ℝ} {s α q : ℝ}

theorem Shape.profile (h : Shape g) : Profile (radius g) (heightLaw g) :=
  h.profile_of_radius h.radius_spec

theorem Shape.moment_integrable (h : Shape g) (hq : 0 < q) :
    IntegrableOn (fun x => (g x)^(q-1)) (positive g) := by
  letI := h.height_prob
  have hi := (h.profile.regular hq).1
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

theorem qOf_mem (hs : 0 < s) (hα : α ∈ Ico (1:ℝ) (1+s)) : qOf s α ∈ Ioc (0:ℝ) 1 :=
  ⟨qOf_pos hs hα.2, add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα.1) hs.le)⟩

/-- Original functional in dimension two, with the integral restricted
to the positive support even at exponent zero. -/
def LF (s : ℝ) (f : Plane → ℝ) (α : ℝ) :=
  (1-α+s)*(1-α+2*s) * (∫ x in positive f, (f x)^(1-α))

theorem SDensity.exponent_identity (h : SDensity s f) (hs : 0 < s) (α : ℝ) (x : Plane) :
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
    LF s f α = 2*s^2 * area (positive f) * (peakValue f)^(1-α) *
      P (heightLaw (toShape s f)) (qOf s α) := by
  have he : (∫ x in positive f, (f x)^(1-α)) =
      (peakValue f)^(1-α) * ∫ x in positive f, (toShape s f x)^(qOf s α - 1) := by
    simp_rw [h.exponent_identity hs α]
    rw [integral_const_mul]
  rw [LF, he, (h.toShape_spec hs).P_eq, h.toShape_support hs]
  have ha := h.area_pos hs
  unfold qOf
  field_simp
  ring

theorem SDensity.LF_log (h : SDensity s f) (hs : 0 < s)
    (hα : α ∈ Ico (1:ℝ) (1+s)) :
    Real.log (LF s f α) = Real.log (2*s^2 * area (positive f)) +
      (1-α)*Real.log (peakValue f) + Real.log (P (heightLaw (toShape s f)) (qOf s α)) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  have hq := qOf_mem hs hα
  have hp := (hg.profile.estimates hq.1 hq.2).pos
  have hz : 0 < 2*s^2 * area (positive f) := mul_pos (by positivity) (h.area_pos hs)
  have hm := Real.rpow_pos_of_pos (h.peak_pos hs) (1-α)
  rw [h.LF_eq hs, Real.log_mul (mul_pos hz hm).ne' hp.ne', Real.log_mul hz.ne' hm.ne',
    Real.log_rpow (h.peak_pos hs)]

theorem SDensity.LF_concave (h : SDensity s f) (hs : 0 < s) :
    ConcaveOn ℝ (Ico (1:ℝ) (1+s)) (fun α => Real.log (LF s f α)) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  refine ⟨convex_Ico _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Ico (1:ℝ) (1+s)) hx hy ha hb hab
  have he := hg.profile.log_concave.2 (qOf_mem hs hx) (qOf_mem hs hy) ha hb hab
  have eq : qOf s (a*x + b*y) = a*qOf s x + b*qOf s y := by
    unfold qOf
    field_simp
    linear_combination -(s+1)*hab
  simp only [smul_eq_mul] at he hxy ⊢
  rw [h.LF_log hs hx, h.LF_log hs hy, h.LF_log hs hxy, eq]
  linarith only [he, congrArg (fun t => t * (Real.log (2*s^2 * area (positive f)) +
    Real.log (peakValue f))) hab]

end Planar.Geometry
