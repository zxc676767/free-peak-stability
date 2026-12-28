import RefSquare
import RefUnit
import RefSum

/-! Variance of the reference sum at every admissible parameter. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Ref
open Center

local instance var_unit_prob : IsProbabilityMeasure unitM := by
  constructor
  simp [unitM,Real.volume_Ioo]

def sigma2 (n : ℕ) (s : ℝ) := ∑ j ∈ Finset.Icc 1 n, 1/(1+(j:ℝ)*s)^2

variable {n : ℕ} {s : ℝ}

theorem mu_succ (n : ℕ) (s : ℝ) : mu (n+1) s = mu n s + 1/(1+((n:ℝ)+1)*s) := by
  unfold mu
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_succ]

theorem sigma2_succ (n : ℕ) (s : ℝ) : sigma2 (n+1) s = sigma2 n s + 1/(1+((n:ℝ)+1)*s)^2 := by
  unfold sigma2
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_succ]

theorem W_second (hs : 0 < 1 + (n:ℝ)*s) :
    Integrable (fun x => W n s x ^ 2) (cube n) ∧
    (∫ x, W n s x ^ 2 ∂cube n) = sigma2 n s + (mu n s)^2 := by
  induction n with
  | zero =>
    simp [W,sigma2,mu]
  | succ n ih =>
    have hn := smaller hs (Nat.le_succ n)
    obtain ⟨hi,he⟩ := ih hn
    have hr : 0 < 1+((n:ℝ)+1)*s := by simpa using hs
    obtain ⟨hi',he'⟩ := second_add (U_integrable hr) (W_integrable hn)
      (U_second_integrable hr) hi
    refine ⟨(split_integrable n s (fun x => x^2)).mpr hi',?_⟩
    rw [split_cube n s (fun x => x^2),he',he,U_mean,W_mean hn,U_second,
      sigma2_succ,mu_succ]
    field_simp
    ring

theorem W_second_integrable (hs : 0 < 1 + (n:ℝ)*s) :
    Integrable (fun x => W n s x ^ 2) (cube n) := (W_second hs).1

theorem W_variance (hs : 0 < 1 + (n:ℝ)*s) :
    (∫ x, (W n s x - mu n s)^2 ∂cube n) = sigma2 n s := by
  rw [(square_center (W_integrable hs) (W_second_integrable hs) _).2,(W_second hs).2,W_mean hs]
  ring

end Planar.Ref
