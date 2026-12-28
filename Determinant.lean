import Curvature
import Endpoint

/-! Sharp bounds with no derivative assumptions on the law. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta

def gain (q r H : ℝ) : ℝ :=
  let J := q*sharpC q*H^2/2
  J*(2*B q r+J+(1-q)*r^2)

theorem gain_nonneg {q r : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (H : ℝ) : 0 ≤ gain q r H := by
  have := B_nonneg hq hr.1 hr.2
  have := sharp_pos hq
  have := sub_nonneg.mpr hu
  unfold gain
  dsimp
  positivity

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
variable (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1)
include hs hq

theorem endpoints_iff_const :
    (∀ᵐ t ∂μ, t = 0 ∨ t = 1) ↔ ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = 1-momR μ q := by
  constructor
  · intro he t ht
    have h := layer_R hs hq
    rw [rho_congr (g := fun _ => cdfL μ (1/2) * 1) q
      (fun s h => by rw [mul_one, cdfL_endpoints he s h]), rho_mul, rho_one hq, mul_one] at h
    exact (cdfL_endpoints he t ht).trans h
  · intro he
    have e : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = (1-momR μ q)*1 := by simpa using he
    apply (momH_eq_zero_iff hs hq).mp
    rw [← layer_H hs hq, pi_congr (g := fun _ => (1-momR μ q)*1) q e,
      rho_congr (g := fun _ => (1-momR μ q)*1) q e, pi_mul, rho_mul, piM_one hq, rho_one hq]
    ring

include hu

theorem bound88_with_slack :
    sharpR q (momR μ q) + gain q (momR μ q) (momH μ q) +
      transform μ q * (momR μ q ^ 2 - deriv (deriv (transform μ)) q) ≤
        detAt (transform μ) q :=
  explicit_gain hq hu (momR_mem hs hq).1 (momR_mem hs hq).2
    (sharp_pos hq).le (aux_sharp hs hq) (minMoment_bound hs hq hu)
    (U_gap μ q) (slope_bound hs hq hu)

theorem bound88 :
    sharpR q (momR μ q) + gain q (momR μ q) (momH μ q) ≤ detAt (transform μ) q :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (transform_pos hs hq hu).le
    (sub_nonneg.mpr (curvature hs hq hu)))) (bound88_with_slack hs hq hu)

theorem bound88_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) :
    sharpR q (momR μ q) + gain q (momR μ q) (momH μ q) < detAt (transform μ) q :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (transform_pos hs hq hu)
    (sub_pos.mpr (curvature_strict hs hq hu hne)))) (bound88_with_slack hs hq hu)

theorem bound88_eq :
    detAt (transform μ) q = sharpR q (momR μ q) + gain q (momR μ q) (momH μ q) ↔
      momH μ q = 0 := by
  rw [momH_eq_zero_iff hs hq]
  constructor
  · intro he
    by_contra h
    exact (bound88_strict hs hq hu h).ne he.symm
  · intro h
    rw [endpoints_det hs h hq, (momH_eq_zero_iff hs hq).mpr h]
    simp [gain]

theorem bound85 : sharpR q (momR μ q) ≤ detAt (transform μ) q :=
  le_trans (le_add_of_nonneg_right (gain_nonneg hq hu (momR_mem hs hq) _)) (bound88 hs hq hu)

theorem bound85_eq :
    detAt (transform μ) q = sharpR q (momR μ q) ↔ ∀ᵐ t ∂μ, t = 0 ∨ t = 1 := by
  refine ⟨fun he => ?_, fun h => endpoints_det hs h hq⟩
  by_contra h
  have := bound88_strict hs hq hu h
  linarith only [this, he, gain_nonneg hq hu (momR_mem hs hq) (momH μ q)]

theorem propagation (he : detAt (transform μ) q = sharpR q (momR μ q)) :
    ∀ v : ℝ, 0 < v → momR μ v = momR μ q ∧ transform μ v = U v (momR μ q) ∧
      detAt (transform μ) v = sharpR v (momR μ q) := by
  intro v hv
  have ha := (bound85_eq hs hq hu).mp he
  rw [endpoints_det hs ha hv, (endpoints_fixed hs ha hq).1,
    (endpoints_fixed hs ha hv).1, (endpoints_fixed hs ha hv).2]
  exact ⟨rfl, rfl, rfl⟩

theorem bound84 :
    (1-q)^2 * momR μ q ^ 4 / 4 ≤ detAt (transform μ) q := by
  apply le_trans _ (bound85 hs hq hu)
  have hr := (momR_mem hs hq).1
  unfold sharpR
  linarith only [show 0 ≤ q*momR μ q ^ 3 by positivity,
    show 0 ≤ q^2*momR μ q ^ 4 by positivity]

theorem bound84_eq :
    detAt (transform μ) q = (1-q)^2 * momR μ q ^ 4 / 4 ↔ momR μ q = 0 := by
  constructor
  · intro he
    by_contra hr
    have h := bound85 hs hq hu
    unfold sharpR at h
    have := lt_of_le_of_ne (momR_mem hs hq).1 (Ne.symm hr)
    linarith only [h, he, show 0 < q*momR μ q ^ 3 by positivity,
      show 0 ≤ q^2*momR μ q ^ 4 by positivity]
  · intro he
    have hm : momH μ q = 0 := by
      linarith [(momR_mem hs (show 0 < q+1 by linarith)).1,
        momH_nonneg hs hq, moment_diff hs hq]
    rw [endpoints_det hs ((momH_eq_zero_iff hs hq).mp hm) hq, he]
    simp [sharpR]

theorem det_nonneg : 0 ≤ detAt (transform μ) q :=
  le_trans (by positivity) (bound84 hs hq hu)

theorem det_zero_iff : detAt (transform μ) q = 0 ↔ momR μ q = 0 := by
  constructor
  · intro he
    apply (bound84_eq hs hq hu).mp
    exact le_antisymm (by rw [he]; positivity) (bound84 hs hq hu)
  · intro hr
    rw [(bound84_eq hs hq hu).mpr hr, hr]
    simp

end

/-- The minimum is attained, even if the prescribed moment is 0 or 1. -/
theorem minimum85 {q r : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    IsLeast {d : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧ momR μ q = r ∧ detAt (transform μ) q = d}
      (sharpR q r) := by
  refine ⟨⟨endpointLaw r, endpoint_prob hr, endpoint_support r, (endpoint_eq hr hq).1,
    (endpoint_eq hr hq).2.2⟩, ?_⟩
  rintro d ⟨μ,hμ,hs,h,h'⟩
  rw [← h', ← h]
  exact bound85 hs hq hu

end Planar
