import CXKernel

/-! Two crossings and the mass and first moment identities for a
difference of lifted densities. No continuity at the cuts is imposed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

structure Balanced (D : ℝ → ℝ) : Prop where
  int : Integrable D
  mom : Integrable (fun t => D t*t)
  mass : (∫ t, D t) = 0
  mean : (∫ t, D t*t) = 0

structure Pattern (D : ℝ → ℝ) (a b : ℝ) : Prop where
  ab : a ≤ b
  left : ∀ t < a, 0 ≤ D t
  mid : ∀ t ∈ Ioo a b, D t ≤ 0
  right : ∀ t > b, 0 ≤ D t
  tail : MonotoneOn (fun t => Real.exp t * D t) (Ioi b)

def cut (u t : ℝ) : ℝ := if u < t then t-u-1 else 0

variable {D : ℝ → ℝ} {a b : ℝ}

theorem cut_repr (D : ℝ → ℝ) (u : ℝ) : (fun t => D t * cut u t) =
    (Ioi u).indicator (fun t => D t * (t-u-1)) := by
  ext t
  simp [cut,indicator,mul_ite]

theorem affine_int (h : Integrable D) (hi : Integrable (fun t => D t*t)) (u : ℝ) :
    Integrable (fun t => D t * (t-u-1)) := by
  simp_rw [mul_sub]
  exact (hi.sub (h.mul_const u)).sub (h.mul_const 1)

theorem cut_int (h : Integrable D) (hi : Integrable (fun t => D t*t)) (u : ℝ) :
    Integrable (fun t => D t * cut u t) := by
  rw [cut_repr]
  exact (affine_int h hi u).indicator measurableSet_Ioi

theorem call_int (h : Integrable D) (hi : Integrable (fun t => D t*t)) (u : ℝ) :
    Integrable (fun t => D t * max (t-u) 0) := by
  have e : (fun t => D t * max (t-u) 0) = (Ioi u).indicator (fun t => D t * (t-u)) := by
    ext t
    by_cases h : u < t
    · rw [indicator_of_mem (show t ∈ Ioi u from h),max_eq_left (sub_nonneg.mpr h.le)]
    · rw [indicator_of_not_mem (show t ∉ Ioi u from h),max_eq_right (sub_nonpos.mpr
        (le_of_not_gt h)),mul_zero]
  rw [e]
  simp_rw [mul_sub]
  exact (hi.sub (h.mul_const u)).indicator measurableSet_Ioi

end Planar.CX

