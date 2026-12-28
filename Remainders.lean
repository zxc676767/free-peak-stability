import Determinant

/-! The three terms of the exact deficit identity for (8.5),
including separate zero sets at every admissible q. -/
noncomputable section
open MeasureTheory Set
namespace Planar
open Delta

def E1 (μ : Measure ℝ) (q : ℝ) : ℝ :=
  (deriv (transform μ) q - B q (momR μ q)) * (deriv (transform μ) q + B q (momR μ q))

def E2 (μ : Measure ℝ) (q : ℝ) : ℝ :=
  transform μ q * ((momR μ q)^2 - deriv (deriv (transform μ)) q)

def E3 (μ : Measure ℝ) (q : ℝ) : ℝ :=
  (momR μ q)^2 * (U q (momR μ q) - transform μ q)

theorem remainder_identity (μ : Measure ℝ) (q : ℝ) :
    detAt (transform μ) q - sharpR q (momR μ q) = E1 μ q + E2 μ q + E3 μ q :=
  three_remainders q (momR μ q) (transform μ q) (deriv (transform μ) q)
    (deriv (deriv (transform μ)) q)

theorem E3_formula (μ : Measure ℝ) (q : ℝ) :
    E3 μ q = q*(1-q)*(momR μ q)^2*momW μ q/2 := by
  rw [E3, U_gap]
  ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
variable (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1)
include hs hq

theorem momW_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : 0 < momW μ q := by
  have h : momH μ q ≠ 0 := mt (momH_eq_zero_iff hs hq).mp hne
  exact lt_of_lt_of_le (mul_pos (sharp_pos hq) (sq_pos_of_ne_zero h)) (aux_sharp hs hq)

theorem momR_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : 0 < momR μ q := by
  have h : momH μ q ≠ 0 := mt (momH_eq_zero_iff hs hq).mp hne
  have hh := lt_of_le_of_ne (momH_nonneg hs hq) (Ne.symm h)
  linarith only [hh, moment_diff hs hq, (momR_mem hs (show 0 < q+1 by linarith)).1]

theorem E3_strict (hu' : q < 1) (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : 0 < E3 μ q := by
  rw [E3_formula]
  have hw := momW_strict hs hq hne
  have hr := momR_strict hs hq hne
  have hl := sub_pos.mpr hu'
  positivity

include hu

theorem momR_lt_one (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : momR μ q < 1 := by
  have h : momH μ q ≠ 0 := mt (momH_eq_zero_iff hs hq).mp hne
  have hh := lt_of_le_of_ne (momH_nonneg hs hq) (Ne.symm h)
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos hq hh) (H_upper hs hq hu))

theorem E1_nonneg : 0 ≤ E1 μ q :=
  mul_nonneg (sub_nonneg.mpr (slope_ge_B hs hq hu))
    (add_nonneg (slope_nonneg hs hq hu) (B_nonneg hq (momR_mem hs hq).1 (momR_mem hs hq).2))

theorem E2_nonneg : 0 ≤ E2 μ q :=
  mul_nonneg (transform_pos hs hq hu).le (sub_nonneg.mpr (curvature hs hq hu))

theorem E3_nonneg : 0 ≤ E3 μ q := by
  rw [E3_formula]
  have hw : 0 ≤ momW μ q :=
    le_trans (mul_nonneg (sharp_pos hq).le (sq_nonneg _)) (aux_sharp hs hq)
  have hl := sub_nonneg.mpr hu
  positivity

theorem slope_gt_B (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) :
    B q (momR μ q) < deriv (transform μ) q := by
  have hw := momW_strict hs hq hne
  have ht := sub_nonneg.mpr (minMoment_bound hs hq hu)
  have hl := sub_nonneg.mpr hu
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (slope_bound hs hq hu))

theorem E1_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : 0 < E1 μ q := by
  have hb := B_nonneg hq (momR_mem hs hq).1 (momR_mem hs hq).2
  have hd := slope_gt_B hs hq hu hne
  exact mul_pos (sub_pos.mpr hd) (add_pos_of_pos_of_nonneg (hb.trans_lt hd) hb)

theorem E2_strict (hne : ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : 0 < E2 μ q :=
  mul_pos (transform_pos hs hq hu) (sub_pos.mpr (curvature_strict hs hq hu hne))

theorem remainders_zero (he : ∀ᵐ t ∂μ, t = 0 ∨ t = 1) :
    E1 μ q = 0 ∧ E2 μ q = 0 ∧ E3 μ q = 0 := by
  have h := remainder_identity μ q
  rw [endpoints_det hs he hq,sub_self] at h
  have h₁ := E1_nonneg hs hq hu
  have h₂ := E2_nonneg hs hq hu
  have h₃ := E3_nonneg hs hq hu
  exact ⟨by linarith, by linarith, by linarith⟩

theorem E1_zero_iff : E1 μ q = 0 ↔ ∀ᵐ t ∂μ, t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, fun he => (remainders_zero hs hq hu he).1⟩
  by_contra hne
  exact (E1_strict hs hq hu hne).ne' h

theorem E2_zero_iff : E2 μ q = 0 ↔ ∀ᵐ t ∂μ, t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, fun he => (remainders_zero hs hq hu he).2.1⟩
  by_contra hne
  exact (E2_strict hs hq hu hne).ne' h

theorem E3_zero_iff : E3 μ q = 0 ↔ (∀ᵐ t ∂μ, t = 0 ∨ t = 1) ∨ q = 1 := by
  constructor
  · intro h
    rcases hu.eq_or_lt with he|hl
    · exact Or.inr he
    left
    by_contra hne
    exact (E3_strict hs hq hl hne).ne' h
  · rintro (he|rfl)
    · exact (remainders_zero hs hq hu he).2.2
    · simp [E3_formula]

end Planar

