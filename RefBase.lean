import CenterModel

/-! The reference time change and its exponential sum for all admissible
parameters, including s = 0 and negative s. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open Center

def T (s y : ℝ) := if s = 0 then y else (1-Real.exp (-s*y))/s

theorem T_zero (s : ℝ) : T s 0 = 0 := by simp [T]

theorem T_add (s d y : ℝ) :
    T s (d+y) = T s d + Real.exp (-s*d) * T s y := by
  by_cases h : s = 0
  · simp [h,T]
  simp only [T, if_neg h, mul_add,Real.exp_add]
  ring

theorem T_deriv (s y : ℝ) : HasDerivAt (T s) (Real.exp (-s*y)) y := by
  by_cases h : s = 0
  · unfold T
    simpa [h] using (hasDerivAt_id' y)
  have h₁ := ((((hasDerivAt_id' y).const_mul (-s)).exp).const_sub 1).div_const s
  simp only [neg_mul, mul_one, neg_neg, mul_neg] at h₁
  convert h₁ using 1
  · ext x
    simp [T, h]
  · rw [neg_mul]
    field_simp

theorem T_strict (s : ℝ) : StrictMono (T s) :=
  strictMono_of_deriv_pos fun y => by rw [(T_deriv s y).deriv]; exact Real.exp_pos _

theorem T_continuous (s : ℝ) : Continuous (T s) :=
  continuous_iff_continuousAt.mpr fun y => (T_deriv s y).continuousAt

theorem T_pos (s : ℝ) {y : ℝ} (hy : 0 < y) : 0 < T s y :=
  (T_zero s) ▸ (T_strict s hy)

variable {n : ℕ} {s : ℝ}

theorem smaller {k : ℕ} (hs : 0 < 1 + (n:ℝ)*s) (hk : k ≤ n) : 0 < 1 + (k:ℝ)*s := by
  rcases le_total 0 s with h|h
  · positivity
  · linarith only [hs,mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ n) h]

theorem rate_pos (hs : 0 < 1 + (n:ℝ)*s) (i : Fin n) : 0 < rate s i := by
  simpa only [rate,Nat.cast_add,Nat.cast_one] using smaller hs (k:=i.val+1) i.isLt

theorem W_nonneg (hs : 0 < 1 + (n:ℝ)*s) : ∀ᵐ x ∂cube n, 0 ≤ W n s x := by
  filter_upwards [cube_support n] with x hx
  exact Finset.sum_nonneg (fun i _ => div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos (hx i).1.le (hx i).2.le)) (rate_pos hs i).le)

theorem coordinate_integrable (hs : 0 < 1 + (n:ℝ)*s) (i : Fin n) :
    Integrable (fun x => -Real.log (x i) / rate s i) (cube n) := by
  by_contra h
  have e := coordinate_mean s i
  rw [integral_undef h] at e
  exact (one_div_pos.mpr (rate_pos hs i)).ne e

theorem W_integrable (hs : 0 < 1 + (n:ℝ)*s) : Integrable (W n s) (cube n) :=
  integrable_finset_sum _ fun i _ => coordinate_integrable hs i

theorem W_mean (hs : 0 < 1 + (n:ℝ)*s) : (∫ x, W n s x ∂cube n) = mu n s := by
  unfold W mu
  rw [integral_finset_sum _ (fun i _ => coordinate_integrable hs i),
    ← Nat.Ico_succ_right, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_one,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinate_mean,rate,Nat.cast_add,Nat.cast_one,add_comm 1 (i:ℝ)]

end Planar.Ref
