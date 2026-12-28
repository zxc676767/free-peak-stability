import BPBase
import BLRemove

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

/-- Change a signed density on a null set to enforce all sign constraints
and a monotone weighted tail simultaneously. -/
theorem version {H : ℝ → ℝ} (hab : a ≤ b)
    (hl : ∀ᵐ t : ℝ, t < a → 0 ≤ D t) (hm : ∀ᵐ t : ℝ, t ∈ Ioo a b → D t ≤ 0)
    (hr : ∀ᵐ t : ℝ, b < t → 0 ≤ D t) (ht : MonotoneOn H (Ioi b))
    (he : ∀ᵐ t : ℝ, b < t → Real.exp t * D t = H t) :
    ∃ E, E =ᵐ[volume] D ∧ Pattern E a b := by
  let E := fun t => if b < t then Real.exp (-t) * max (H t) 0 else
    if t < a then max (D t) 0 else min (D t) 0
  have hh (t) (h : b < t) : Real.exp t * E t = max (H t) 0 := by
    unfold E
    rw [if_pos h,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  refine ⟨E,?_,hab,?_,?_,?_,?_⟩
  · filter_upwards [hl,hm,hr,he,ae_ne_real a,ae_ne_real b] with t h₁ h₂ h₃ h₄ ha hb
    rcases lt_or_gt_of_ne hb with h|h
    · unfold E
      rw [if_neg (not_lt.mpr h.le)]
      rcases lt_or_gt_of_ne ha with h'|h'
      · rw [if_pos h',max_eq_left (h₁ h')]
      rw [if_neg (not_lt.mpr h'.le),min_eq_left (h₂ ⟨h',h⟩)]
    apply mul_left_cancel₀ (Real.exp_pos t).ne'
    rw [hh t h,← h₄ h,max_eq_left (mul_nonneg (Real.exp_pos _).le (h₃ h))]
  · intro t h
    simp [E,h,not_lt.mpr (h.le.trans hab)]
  · intro t h
    simp [E,not_lt.mpr h.1.le,not_lt.mpr h.2.le]
  · intro t h
    unfold E
    rw [if_pos h]
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  · intro t h u h' htu
    dsimp only
    rw [hh t h,hh u h']
    exact max_le_max (ht h h' htu) le_rfl

theorem remove_ae {H : ℝ → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable X μ) (hj : Integrable Y ν) (h : (∫ x,X x ∂μ) = ∫ y,Y y ∂ν)
    (hd : D =ᵐ[volume] (fun t => p ν Y t - p μ X t)) (hab : a ≤ b)
    (hl : ∀ᵐ t : ℝ, t < a → 0 ≤ D t) (hm : ∀ᵐ t : ℝ, t ∈ Ioo a b → D t ≤ 0)
    (hr : ∀ᵐ t : ℝ, b < t → 0 ≤ D t) (ht : MonotoneOn H (Ioi b))
    (he : ∀ᵐ t : ℝ, b < t → Real.exp t * D t = H t) :
    Sharp μ X ν Y (D =ᵐ[volume] 0) ∧
      Sharp (μ.prod noise) (Z X) (ν.prod noise) (Z Y) (D =ᵐ[volume] 0) := by
  obtain ⟨E,hE,hp⟩ := version hab hl hm hr ht he
  have hh : D =ᵐ[volume] 0 ↔ E =ᵐ[volume] 0 :=
    ⟨fun h' => hE.trans h',fun h' => hE.symm.trans h'⟩
  rw [hh]
  exact remove_noise hx hy hi hj h (hE.trans hd) hp

end Planar.BL
