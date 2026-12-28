import Profiles
import Line
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! From the differential determinant to Jensen concavity on (0,1].
The pointwise identity at the upper endpoint uses genuine two-sided derivatives. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
open Delta

theorem log_second {f : ℝ → ℝ} {q : ℝ}
    (hf : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ f t)
    (h2 : DifferentiableAt ℝ (deriv f) q) (hp : 0 < f q) :
    HasDerivAt (deriv (fun t => Real.log (f t))) (-detAt f q / (f q)^2) q := by
  have h1 := hf.self_of_nhds
  have e : deriv (fun t => Real.log (f t)) =ᶠ[𝓝 q] (fun t => deriv f t / f t) := by
    filter_upwards [hf, h1.continuousAt.eventually (eventually_gt_nhds hp)] with t ht hpt
    exact (ht.hasDerivAt.log (ne_of_gt hpt)).deriv
  convert (h2.hasDerivAt.div h1.hasDerivAt hp.ne').congr_of_eventuallyEq e using 1
  unfold detAt
  ring

/-- For a positive, twice differentiable function on a convex set, the
nonnegative determinant implies ordinary concavity of the logarithm. -/
theorem log_concave_of_det {S : Set ℝ} {f : ℝ → ℝ} (hS : Convex ℝ S)
    (hp : ∀ t ∈ S, 0 < f t)
    (h1 : ∀ t ∈ S, DifferentiableAt ℝ f t)
    (h2 : ∀ t ∈ S, DifferentiableAt ℝ (deriv f) t)
    (hd : ∀ t ∈ S, 0 ≤ detAt f t) :
    ConcaveOn ℝ S (fun t => Real.log (f t)) := by
  have hl (t : ℝ) (ht : t ∈ S) :=
    ((h1 t ht).hasDerivAt.log (hp t ht).ne').differentiableAt
  have hll (t : ℝ) (ht : t ∈ interior S) :=
    log_second (f := f) (q := t)
      ((show ∀ᶠ x in 𝓝 t, x ∈ S from mem_interior_iff_mem_nhds.mp ht).mono h1)
      (h2 t (interior_subset ht)) (hp t (interior_subset ht))
  refine concaveOn_of_deriv2_nonpos hS
    (fun t ht => (hl t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hl t (interior_subset ht)).differentiableWithinAt)
    (fun t ht => (hll t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  change deriv (deriv (fun t => Real.log (f t))) t ≤ 0
  rw [(hll t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd t (interior_subset ht))) (sq_nonneg _)

variable {D : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ}

theorem Line.log_concave (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hd : ConcaveOn ℝ (Icc (0:ℝ) 1) D) (h0 : D 0 = 1) (h1 : 0 ≤ D 1)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t) :
    ConcaveOn ℝ (Ioc (0:ℝ) 1) (fun v => Real.log (Line.P ν v)) := by
  refine log_concave_of_det (convex_Ioc _ _) ?_ ?_ ?_ ?_
  · exact fun t ht => (Line.line_bound hv hd h0 h1 hu he ht.1 ht.2).1
  · exact fun t ht => (Line.line_regularity hv hd h0 h1 hu he ht.1).2.1
  · exact fun t ht => (Line.line_regularity hv hd h0 h1 hu he ht.1).2.2
  · exact fun t ht => (Line.line_bound hv hd h0 h1 hu he ht.1 ht.2).2.2

namespace Profile

theorem log_concave (h : Profile D ν) :
    ConcaveOn ℝ (Ioc (0:ℝ) 1) (fun v => Real.log (P ν v)) := by
  refine log_concave_of_det (convex_Ioc _ _) ?_ ?_ ?_ ?_
  · exact fun t ht => (h.estimates ht.1 ht.2).pos
  · exact fun t ht => (h.regular ht.1).2.1
  · exact fun t ht => (h.regular ht.1).2.2
  · exact fun t ht => (h.estimates ht.1 ht.2).logConcavity

theorem log_second_eq (h : Profile D ν) (hq : 0 < q) (hu : q ≤ 1) :
    deriv (deriv (fun v => Real.log (P ν v))) q = -detAt (P ν) q / (P ν q)^2 := by
  apply HasDerivAt.deriv
  apply log_second _ (h.regular hq).2.2 (h.estimates hq hu).pos
  filter_upwards [eventually_gt_nhds hq] with v hv
  exact (h.regular hv).2.1

theorem log_second_zero_iff (h : Profile D ν) (hq : 0 < q) (hu : q ≤ 1) :
    deriv (deriv (fun v => Real.log (P ν v))) q = 0 ↔ mStar D q = 0 := by
  obtain ⟨μ,hμ,hs,_,hm,hp⟩ := h.representation
  rw [h.log_second_eq hq hu, div_eq_zero_iff, or_iff_left (pow_ne_zero 2
    (h.estimates hq hu).pos.ne'), neg_eq_zero, detAt_congr hq hp, hm q hq, det_zero_iff hs hq hu]

end Profile
end Planar
