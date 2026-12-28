import AnalyticHeightLaw
import PlaneCurvature
import RealLineDensity

/-! Consequences of the direct power series for one- and two-dimensional
height laws, their normalized moments, and the original functionals. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

namespace Geometry
variable {s α p q : ℝ} {g f : Plane → ℝ}

theorem Shape.power_integrable (h : Shape g) (hp : -1 < p) :
    Integrable (fun x : ℝ => x^p) (heightLaw g) := by
  letI := h.height_prob
  simpa only [add_sub_cancel_right] using
    (h.profile.regular (show 0 < p+1 by linarith)).1

theorem Shape.moment_analytic (h : Shape g) :
    AnalyticOnNhd ℝ (fun p : ℝ => ∫ x, x^p ∂heightLaw g) (Ioi (-1:ℝ)) :=
  Height.analytic h.height_support (fun _ hp => h.power_integrable hp)

theorem Shape.moment_derivatives (h : Shape g) (hp : -1 < p) (n : ℕ) :
    Integrable (fun x : ℝ => x^p * (Real.log x)^n) (heightLaw g) ∧
    iteratedDeriv n (fun v : ℝ => ∫ x, x^v ∂heightLaw g) p =
      ∫ x, x^p * (Real.log x)^n ∂heightLaw g :=
  ⟨Height.weighted_integrable h.height_support (fun _ hv => h.power_integrable hv) hp n,
    Height.derivatives h.height_support (fun _ hv => h.power_integrable hv) hp n⟩

theorem Shape.P_analytic (h : Shape g) (hq : 0 < q) :
    AnalyticAt ℝ (P (heightLaw g)) q := by
  letI := h.height_prob
  have ha := Height.analytic_shift h.height_support
    (fun _ hv => (h.profile.regular hv).1) hq
  have hc : AnalyticAt ℝ (fun t : ℝ => t*(t+1)/2) q :=
    (analyticAt_id.fun_mul (analyticAt_id.fun_add analyticAt_const)).fun_div
      analyticAt_const (by norm_num)
  exact hc.fun_mul ha

theorem Shape.logP_analytic (h : Shape g) (hq : 0 < q) :
    AnalyticAt ℝ (fun v => Real.log (P (heightLaw g) v)) q :=
  (Height.log_analytic (h.P_pos hq)).comp' (h.P_analytic hq)

theorem SDensity.LF_analytic (h : SDensity s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (LF s f) (Iio (1+s)) := by
  intro α hα
  have he : AnalyticAt ℝ (qOf s) α :=
    analyticAt_const.fun_add ((analyticAt_const.fun_sub analyticAt_id).fun_div
      analyticAt_const hs.ne')
  have hp := ((h.toShape_spec hs).P_analytic (qOf_pos hs hα)).comp' he
  have hc : AnalyticAt ℝ (fun _ : ℝ => 2*s^2 * area (positive f)) α :=
    analyticAt_const
  refine ((hc.fun_mul (Height.positive_base (h.peak_pos hs) α)).fun_mul hp).congr ?_
  exact Eventually.of_forall (fun t => (h.LF_eq hs t).symm)

theorem SDensity.logLF_analytic (h : SDensity s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (fun t => Real.log (LF s f t)) (Iio (1+s)) :=
  fun _ ht => (Height.log_analytic (h.LF_pos hs ht)).comp' (h.LF_analytic hs _ ht)

end Geometry

namespace RealLine
variable {s α p q : ℝ} {g f : ℝ → ℝ}

theorem Shape.power_integrable (h : Shape g) (hp : -1 < p) :
    Integrable (fun x : ℝ => x^p) (heightLaw g) := by
  letI := h.height_prob
  simpa only [add_sub_cancel_right] using
    (h.regular (show 0 < p+1 by linarith)).1

theorem Shape.moment_analytic (h : Shape g) :
    AnalyticOnNhd ℝ (fun p : ℝ => ∫ x, x^p ∂heightLaw g) (Ioi (-1:ℝ)) :=
  Height.analytic h.height_support (fun _ hp => h.power_integrable hp)

theorem Shape.moment_derivatives (h : Shape g) (hp : -1 < p) (n : ℕ) :
    Integrable (fun x : ℝ => x^p * (Real.log x)^n) (heightLaw g) ∧
    iteratedDeriv n (fun v : ℝ => ∫ x, x^v ∂heightLaw g) p =
      ∫ x, x^p * (Real.log x)^n ∂heightLaw g :=
  ⟨Height.weighted_integrable h.height_support (fun _ hv => h.power_integrable hv) hp n,
    Height.derivatives h.height_support (fun _ hv => h.power_integrable hv) hp n⟩

theorem Shape.P_analytic (h : Shape g) (hq : 0 < q) :
    AnalyticAt ℝ (Line.P (heightLaw g)) q := by
  letI := h.height_prob
  have ha := Height.analytic_shift h.height_support
    (fun _ hv => (h.regular hv).1) hq
  exact analyticAt_id.fun_mul ha

theorem Shape.logP_analytic (h : Shape g) (hq : 0 < q) :
    AnalyticAt ℝ (fun v => Real.log (Line.P (heightLaw g) v)) q :=
  (Height.log_analytic (h.P_pos hq)).comp' (h.P_analytic hq)

theorem SDensity.LF_analytic (h : SDensity s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (LF s f) (Iio (1+s)) := by
  intro α hα
  have he : AnalyticAt ℝ (qOf s) α :=
    analyticAt_const.fun_add ((analyticAt_const.fun_sub analyticAt_id).fun_div
      analyticAt_const hs.ne')
  have hp := ((h.toShape_spec hs).P_analytic (qOf_pos hs hα)).comp' he
  have hc : AnalyticAt ℝ (fun _ : ℝ => s * length (positive f)) α :=
    analyticAt_const
  refine ((hc.fun_mul (Height.positive_base (h.peak_pos hs) α)).fun_mul hp).congr ?_
  exact Eventually.of_forall (fun t => (h.LF_eq hs t).symm)

theorem SDensity.logLF_analytic (h : SDensity s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (fun t => Real.log (LF s f t)) (Iio (1+s)) :=
  fun _ ht => (Height.log_analytic (h.LF_pos hs ht)).comp' (h.LF_analytic hs _ ht)

end RealLine

end Planar
