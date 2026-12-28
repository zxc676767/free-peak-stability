import RefBase
import CenterBound

/-! Centered exponential moments for the entire admissible range of s.
The smallest exponential rate is the lower of the first and last rates. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Ref
open Center

variable {n : ℕ} {s α : ℝ}

theorem rate_lower (s : ℝ) (i : Fin n) :
    min (1+s) (1+(n:ℝ)*s) ≤ rate s i := by
  have hj : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
  unfold rate
  rcases le_total 0 s with h|h
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (i:ℕ)) h]
  · exact (min_le_right _ _).trans (add_le_add_left (mul_le_mul_of_nonpos_right hj h) _)

theorem all_moment (hs : 0 < 1 + (n:ℝ)*s) (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    (∫ x, Real.exp (α * W n s x) ∂cube n) =
      ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  let f := fun (i : Fin n) (t : ℝ) => Real.exp (α * (-Real.log t / rate s i))
  have e (x : Fin n → ℝ) : Real.exp (α * W n s x) = ∏ i, f i (x i) := by
    rw [W,Finset.mul_sum,Real.exp_sum]
  simp_rw [e]
  rw [cube_product,← Nat.Ico_succ_right,Finset.prod_Ico_eq_prod_range,Nat.succ_sub_one,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  unfold f
  rw [exponential_factor (rate_pos hs i) (ha.trans_le (rate_lower s i)),
    rate,Nat.cast_add,Nat.cast_one,add_comm 1 (i:ℝ)]

theorem all_centered (hs : 0 < 1 + (n:ℝ)*s) (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    (∫ x, Real.exp (α*(W n s x-mu n s)) ∂cube n) =
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  have he (x : Fin n → ℝ) : Real.exp (α*(W n s x-mu n s)) =
      Real.exp (-α*mu n s) * Real.exp (α * W n s x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [he]
  rw [integral_const_mul,all_moment hs ha]

theorem all_integrable (hs : 0 < 1 + (n:ℝ)*s) (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    Integrable (fun x => Real.exp (α*(W n s x-mu n s))) (cube n) := by
  by_contra h
  have e := all_centered hs ha
  rw [integral_undef h] at e
  apply (ne_of_lt _ : (0:ℝ) ≠ _) e
  refine mul_pos (Real.exp_pos _) ?_
  rw [← Nat.Ico_succ_right,Finset.prod_Ico_eq_prod_range,Nat.succ_sub_one,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_pos
  intro i _
  rw [Nat.cast_add,Nat.cast_one,add_comm 1 (i:ℝ)]
  exact div_pos (rate_pos hs i) (sub_pos.mpr (ha.trans_le (rate_lower s i)))

theorem all_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Y : Ω → ℝ} {s α : ℝ} {n : ℕ}
    (hi : Integrable Y ν) (hs : 0 < 1 + (n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s))
    (ho : ConvexOrder ν (fun y => Y y - ∫ x, Y x ∂ν)
      (cube n) (fun x => W n s x - mu n s)) :
    Integrable (fun y => Real.exp (α * (Y y - ∫ x, Y x ∂ν))) ν ∧
    (∫ y, Real.exp (α * (Y y - ∫ x, Y x ∂ν)) ∂ν) ≤
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  rw [← all_centered hs ha]
  exact exp_of_convex_order (hi.sub (integrable_const _))
    ((W_integrable hs).sub (integrable_const _)) ho (all_integrable hs ha)

end Planar.Ref
