import JYMixture

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center

theorem upper_exp (n : ℕ) (h : 0 ≤ s) :
    1 ≤ (1+(n:ℝ)*s) * Real.exp (-s * mu n s) := by
  induction n with
  | zero => simp [mu]
  | succ n ih =>
    rw [mu_succ,Nat.cast_succ,mul_add,Real.exp_add,← mul_assoc,mul_right_comm]
    refine ih.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hp : 0 < 1+((n:ℝ)+1)*s := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-s*(1/(1+((n:ℝ)+1)*s)))) hp.le)
    field_simp
    ring

theorem lower_exp (hs : 0 < 1+(n:ℝ)*s) (h : s ≤ 0) :
    1+((n:ℝ)+1)*s ≤ Real.exp (s*mu n s) := by
  induction n with
  | zero => simpa [mu] using h
  | succ n ih =>
    have hi := ih (smaller hs (Nat.le_succ n))
    rw [Nat.cast_succ] at hs
    rw [mu_succ,Nat.cast_succ,mul_add,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (s*(1/(1+((n:ℝ)+1)*s)))) hs.le)
    field_simp
    ring

theorem mu_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < mu n s := by
  unfold mu
  exact Finset.sum_pos (fun _ hj => one_div_pos.mpr (smaller hs (Finset.mem_Icc.mp hj).2))
    ⟨n,Finset.mem_Icc.mpr ⟨hn,le_rfl⟩⟩

theorem Q_bound (hs : 0 < 1+(n:ℝ)*s) :
    T s (mu n s) ≤ ((n:ℝ)+1) * Real.exp (-s*mu n s) := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have h₁ := mul_le_mul_of_nonneg_right (lower_exp hs h.le) (Real.exp_pos (-s*mu n s)).le
    rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at h₁
    rw [T,if_neg h.ne,div_le_iff_of_neg h,neg_mul]
    linarith
  · simp [T,BL.mu_log]
  have h₁ := upper_exp n h.le
  rw [T,if_neg h.ne',div_le_iff₀ h]
  linarith [mul_pos h (Real.exp_pos (-s*mu n s))]

end Planar.JY
