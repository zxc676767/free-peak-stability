import Z8GSquare
import RefSquare

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)


theorem mass_difference (hi : Integrable U μ) (t : ℝ) :
    t - (∫ x, U x ∂μ) = mass μ (fun x => t-U x) - mass μ (fun x => U x-t) := by
  have hL : Integrable (fun x => max (t-U x) 0) μ :=
    ((integrable_const _).sub hi).sup (integrable_const _)
  have hR : Integrable (fun x => max (U x-t) 0) μ :=
    (hi.sub (integrable_const _)).sup (integrable_const _)
  unfold mass
  rw [←integral_sub hL hR]
  have h (x : Ω) : max (t-U x) 0 - max (U x-t) 0 = t-U x := by
    rcases le_total t (U x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  simp_rw [h]
  rw [integral_sub (integrable_const _) hi]
  simp

theorem square_left (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ) (t : ℝ) :
    Integrable (fun x => (t-U x)^2) μ := by
  simp_rw [show ∀ x, (t-U x)^2 = (U x-t)^2 by intro x;ring]
  exact (Ref.square_center hi hj t).1

theorem square_sum (hi : Integrable U μ) (hj : Integrable (fun x => U x^2) μ) (t : ℝ) :
    square μ (fun x => t-U x) + square μ (fun x => U x-t) =
      (∫ x, (U x - ∫ z, U z ∂μ)^2 ∂μ) + (t-∫ x, U x ∂μ)^2 := by
  have hL := sq_integrable (U:=fun x => t-U x)
    ((integrable_const _).sub hi) (square_left hi hj t)
  have hR := sq_integrable (U:=fun x => U x-t)
    (hi.sub (integrable_const _)) (Ref.square_center hi hj t).1
  unfold square
  rw [←integral_add hL hR]
  have h (x : Ω) : (max (t-U x) 0)^2 + (max (U x-t) 0)^2 = (U x-t)^2 := by
    rcases le_total t (U x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  simp_rw [h]
  rw [(Ref.square_center hi hj t).2,Ref.var_eq hi hj]
  ring

end Planar.Z8G
