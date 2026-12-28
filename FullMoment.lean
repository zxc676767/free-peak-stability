import PositiveGlue
import PositiveMid
import PlaneCurvature

/-! Log concavity on the full domain. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar
variable {D : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
namespace Pos

theorem full {n : ℕ} (hn : n = 1 ∨ n = 2) (hd : Radius D)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t ^ n)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hr : ∀ q : ℝ, 0 < q → Integrable (fun x : ℝ => x^(q-1)) ν ∧
      DifferentiableAt ℝ (normalized n ν) q ∧ DifferentiableAt ℝ (deriv (normalized n ν)) q)
    (hl : ConcaveOn ℝ (Ioc (0:ℝ) 1) (fun v => Real.log (normalized n ν v))) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun v => Real.log (normalized n ν v)) := by
  have hp (q : ℝ) (hq : 0 < q) : 0 < normalized n ν q := by
    have h : ∀ᵐ x ∂ν, 0 < x^(q-1) := hv.mono (fun _ hx => Real.rpow_pos_of_pos hx.1 _)
    apply mul_pos (factor_pos n hq)
    apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ hx => hx.le) (hr q hq).1).mpr
    have hfull : Function.support (fun t : ℝ => t^(q-1)) =ᵐ[ν] univ := by
      filter_upwards [h] with t ht
      exact propext ⟨fun _ => mem_univ t, fun _ => ht.ne'⟩
    rw [measure_congr hfull, measure_univ]
    exact zero_lt_one
  refine glue hp (fun _ h => (hr _ h).2.1) (hr _ zero_lt_one).2.2 hl ?_
  intro x y hx hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact mid_strict hn hd he hv hp hx h
  · rw [show (x+x)/2=x by ring,two_mul]
  · rw [add_comm x y,add_comm (Real.log _)]
    exact mid_strict hn hd he hv hp hy h
end Pos

theorem Line.log_concave_full (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hd : ConcaveOn ℝ (Icc (0:ℝ) 1) D) (h0 : D 0 = 1) (h1 : 0 ≤ D 1)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun v => Real.log (Line.P ν v)) := by
  have e : Pos.normalized 1 ν = Line.P ν := by ext; simp [Pos.normalized,Pos.factor,Line.P]
  rw [← e]
  refine Pos.full (Or.inl rfl) ⟨hd,h0,h1,hu⟩ (fun t ht => by rw [he t ht,pow_one]) hv ?_ ?_
  · rw [e]; exact fun _ h => Line.line_regularity hv hd h0 h1 hu he h
  · rw [e]; exact Line.log_concave hv hd h0 h1 hu he

theorem Profile.log_concave_full (h : Profile D ν) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun v => Real.log (P ν v)) := by
  have e : Pos.normalized 2 ν = P ν := by ext; norm_num [Pos.normalized,Pos.factor,P]
  rw [← e]
  refine Pos.full (Or.inr rfl) h.toRadius h.tail h.support ?_ ?_
  · rw [e]; exact fun _ ht => h.regular ht
  · rw [e]; exact h.log_concave

namespace Geometry
theorem SDensity.LF_concave_full {s : ℝ} {f : Plane → ℝ} (h : SDensity s f) (hs : 0 < s) :
    ConcaveOn ℝ (Iio (1+s)) (fun α => Real.log (LF s f α)) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  refine ⟨convex_Iio _,?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Iio (1+s)) hx hy ha hb hab
  have he := hg.profile.log_concave_full.2 (qOf_pos hs hx) (qOf_pos hs hy) ha hb hab
  have eq : qOf s (a*x + b*y) = a*qOf s x + b*qOf s y := by
    unfold qOf
    field_simp
    linear_combination -(s+1)*hab
  simp only [smul_eq_mul] at he hxy ⊢
  rw [h.LF_log_full hs hx,h.LF_log_full hs hy,h.LF_log_full hs hxy,eq]
  linarith only [he,congrArg (fun t => t * (Real.log (2*s^2 * area (positive f)) +
    Real.log (peakValue f))) hab]
end Geometry
end Planar
