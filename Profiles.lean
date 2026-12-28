import Determinant
import Upper
import HeightLaw
import ProfileLaw

/-! The planar theorem at the level of the concave radius and the height law.
The variable v is free when differentiating P. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar
open Delta

def mStar (D : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * ∫ t in Ioo (0:ℝ) 1, t^(v-2) * (D t - 1 + t)

def P (ν : Measure ℝ) (v : ℝ) : ℝ := v*(v+1)/2 * ∫ x, x^(v-1) ∂ν

structure Radius (D : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc (0:ℝ) 1) D
  initial : D 0 = 1
  terminal : 0 ≤ D 1
  upper : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1

structure Profile (D : ℝ → ℝ) (ν : Measure ℝ) : Prop extends Radius D where
  support : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1
  tail : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (D t)^2

variable {D : ℝ → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : ℝ}

theorem Radius.law (hd : Radius D) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t :=
  profile_law hd.concave hd.initial hd.terminal hd.upper

theorem Radius.realize (hd : Radius D) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Profile D ν := by
  obtain ⟨μ,hμ,_,he⟩ := hd.law
  obtain ⟨ν,hν,hv,hh⟩ := height_law μ
  exact ⟨ν,hν,hd,hv,fun t ht => by rw [he t ht,hh t ht]⟩

theorem mStar_eq (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t) (hq : 0 < q) :
    mStar D q = momR μ q := by
  rw [momR, tail_pow μ (A := fun x => x) measurable_id hs hq, mStar, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change q*(t^(q-2)*(D t - 1 + t)) = (q*t^(q-1))*μ.real (Ici t)
  have ht' : t^(q-1) = t^(q-2)*t := by
    rw [show q-1 = q-2+1 by ring, Real.rpow_add ht.1, Real.rpow_one]
  rw [he t ht, ← compl_Iio, measureReal_compl measurableSet_Iio,
    measureReal_univ_eq_one, ht', cdfL]
  ring

theorem transform_bounds (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1) :
    Bounds (transform μ) q := by
  obtain ⟨ν,hν,hv,he⟩ := height_law μ
  exact ⟨transform_pos hs hq hu, slope_nonneg hs hq hu, transform_upper hs hv he hq,
    det_nonneg hs hq hu⟩

namespace Profile

theorem representation (h : Profile D ν) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t) ∧
      (∀ v : ℝ, 0 < v → mStar D v = momR μ v) ∧
      (∀ v : ℝ, 0 < v → P ν v = transform μ v) := by
  obtain ⟨μ,hμ,hs,he⟩ := h.toRadius.law
  refine ⟨μ,hμ,hs,he,fun _ hv => mStar_eq hs he hv,fun _ hv => ?_⟩
  exact height_moment hs h.support (fun t ht => by rw [h.tail t ht, he t ht]) hv

variable (h : Profile D ν) (hq : 0 < q) (hu : q ≤ 1)
include h hq

theorem regular :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧ DifferentiableAt ℝ (P ν) q ∧
      DifferentiableAt ℝ (deriv (P ν)) q := by
  obtain ⟨μ,hμ,hs,he,_,hp⟩ := h.representation
  have e : P ν =ᶠ[𝓝 q] transform μ := by
    filter_upwards [lt_mem_nhds hq] with v hv
    exact hp v hv
  exact ⟨height_integrable (μ := μ) h.support (fun t ht => by rw [h.tail t ht, he t ht]) hq,
    ((first_transform hs hq).congr_of_eventuallyEq e).differentiableAt,
    ((second_transform hs hq).congr_of_eventuallyEq e.deriv).differentiableAt⟩

include hu

theorem estimates : Bounds (P ν) q := by
  obtain ⟨μ,hμ,hs,_,_,hp⟩ := h.representation
  have e : P ν =ᶠ[𝓝 q] transform μ := by
    filter_upwards [lt_mem_nhds hq] with v hv
    exact hp v hv
  have b := transform_bounds hs hq hu
  constructor
  · rw [hp q hq]; exact b.pos
  · rw [e.deriv_eq]; exact b.mono
  · rw [e.deriv_eq, hp q hq]; exact b.upper
  · rw [detAt_congr hq hp]; exact b.logConcavity

theorem sharp :
    sharpR q (mStar D q) ≤ detAt (P ν) q ∧
    (detAt (P ν) q = sharpR q (mStar D q) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-mStar D q)*t) := by
  obtain ⟨μ,hμ,hs,he,hm,hp⟩ := h.representation
  rw [detAt_congr hq hp, hm q hq, bound85_eq hs hq hu, endpoints_iff_const hs hq]
  refine ⟨bound85 hs hq hu, ?_⟩
  constructor
  · intro ha t ht
    rw [he t ht,ha t ht,mul_comm t]
  · intro ha t ht
    apply mul_left_cancel₀ ht.1.ne'
    linarith only [he t ht, ha t ht]

theorem refined :
    sharpR q (mStar D q) + gain q (mStar D q) (mStar D q - mStar D (q+1)) ≤
      detAt (P ν) q ∧
    (detAt (P ν) q = sharpR q (mStar D q) + gain q (mStar D q) (mStar D q - mStar D (q+1))
      ↔ mStar D q = mStar D (q+1)) := by
  obtain ⟨μ,hμ,hs,_,hm,hp⟩ := h.representation
  rw [detAt_congr hq hp, hm q hq, hm (q+1) (by linarith), ← moment_diff hs hq,
    bound88_eq hs hq hu, moment_diff hs hq, sub_eq_zero]
  exact ⟨by rw [← moment_diff hs hq]; exact bound88 hs hq hu, Iff.rfl⟩

theorem all_exponents (he : detAt (P ν) q = sharpR q (mStar D q)) :
    ∀ v : ℝ, 0 < v → mStar D v = mStar D q ∧ P ν v = U v (mStar D q) ∧
      detAt (P ν) v = sharpR v (mStar D q) := by
  obtain ⟨μ,hμ,hs,_,hm,hp⟩ := h.representation
  rw [detAt_congr hq hp, hm q hq] at he
  intro v hv
  rw [hm v hv, hm q hq, hp v hv, detAt_congr hv hp]
  exact propagation hs hq hu he v hv

end Profile

theorem affine_radius {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Radius (fun t => 1-(1-r)*t) := by
  refine ⟨⟨convex_Icc _ _, ?_⟩, by simp, by simpa using hr.1, ?_⟩
  · intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linarith only [hab]
  · intro t ht
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr.2) ht.1.le)

/-- Sharpness over the class of radii with an actual height distribution. -/
theorem profile_minimum {r : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    IsLeast {d : ℝ | ∃ (D : ℝ → ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧
      Profile D ν ∧ mStar D q = r ∧ detAt (P ν) q = d} (sharpR q r) := by
  constructor
  · obtain ⟨ν,hν,h⟩ := (affine_radius hr).realize
    letI := endpoint_prob hr
    have m : mStar (fun t => 1-(1-r)*t) q = r := by
      rw [mStar_eq (endpoint_support r)
        (fun t ht => by rw [endpoint_cdf hr t ht, mul_comm t]) hq, (endpoint_eq hr hq).1]
    refine ⟨_,ν,hν,h,m,?_⟩
    rw [← m]
    exact (h.sharp hq hu).2.mpr (fun t _ => by rw [m])
  · rintro d ⟨D,ν,hν,h,hm,he⟩
    rw [← hm, ← he]
    exact (h.sharp hq hu).1

end Planar
