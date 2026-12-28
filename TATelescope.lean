import RefVariance

/-! Integral comparison of the exponential variances. The exact
telescoping increment lies between the two adjacent summands for
either sign of the parameter. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.TA
open Ref
variable {n j : ℕ} {s : ℝ}

def scale (n : ℕ) (s : ℝ) := (n:ℝ)/(1+(n:ℝ)*s)
def term (j : ℕ) (s : ℝ) := 1/(1+(j:ℝ)*s)^2
def largest (n : ℕ) (s : ℝ) := max 1 (term n s)

theorem term_pos (hs : 0 < 1+(n:ℝ)*s) : 0 < term n s :=
  div_pos one_pos (sq_pos_of_pos hs)

theorem scale_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < scale n s :=
  div_pos (by exact_mod_cast hn) hs

theorem step (hs : 0 < 1+((n+1:ℕ):ℝ)*s) :
    scale (n+1) s = scale n s + 1 / ((1+(n:ℝ)*s)*(1+((n:ℝ)+1)*s)) := by
  have hp := Ref.smaller hs (Nat.le_succ n)
  rw [Nat.cast_succ] at hs
  rw [scale,scale,Nat.cast_succ]
  field_simp
  ring

theorem bounds (hs : 0 < 1+(n:ℝ)*s) :
    (0 ≤ s → sigma2 n s ≤ scale n s ∧ scale n s ≤ sigma2 n s + 1 - term n s) ∧
    (s ≤ 0 → scale n s ≤ sigma2 n s ∧ sigma2 n s + 1 - term n s ≤ scale n s) := by
  induction n with
  | zero => simp [sigma2,scale,term]
  | succ n ih =>
    have hp := Ref.smaller hs (Nat.le_succ n)
    obtain ⟨hpos,hneg⟩ := ih hp
    rw [step hs,sigma2_succ,term,Nat.cast_succ]
    rw [Nat.cast_succ] at hs
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := hpos h
      have he : 1+(n:ℝ)*s ≤ 1+((n:ℝ)+1)*s := by linarith
      constructor
      · exact add_le_add ha (one_div_le_one_div_of_le (mul_pos hp hs)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right he hs.le))
      have hh := one_div_le_one_div_of_le (sq_pos_of_pos hp)
        (show (1+(n:ℝ)*s)^2 ≤ (1+(n:ℝ)*s)*(1+((n:ℝ)+1)*s) by
          rw [sq]; exact mul_le_mul_of_nonneg_left he hp.le)
      unfold term at hb
      linarith only [hh,hb]
    intro h
    obtain ⟨ha,hb⟩ := hneg h
    have he : 1+((n:ℝ)+1)*s ≤ 1+(n:ℝ)*s := by linarith
    constructor
    · exact add_le_add ha (one_div_le_one_div_of_le (sq_pos_of_pos hs)
        (by rw [sq]; exact mul_le_mul_of_nonneg_right he hs.le))
    have hh := one_div_le_one_div_of_le (mul_pos hp hs)
      (show (1+(n:ℝ)*s)*(1+((n:ℝ)+1)*s) ≤ (1+(n:ℝ)*s)^2 by
        rw [sq]; exact mul_le_mul_of_nonneg_left he hp.le)
    unfold term at hb
    linarith only [hh,hb]

theorem error (hs : 0 < 1+(n:ℝ)*s) :
    |sigma2 n s - scale n s| ≤ |1 - term n s| := by
  rcases le_total 0 s with h|h
  · obtain ⟨ha,hb⟩ := (bounds hs).1 h
    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    exact le_trans (by linarith : -(sigma2 n s - scale n s) ≤ 1 - term n s) (le_abs_self _)
  obtain ⟨ha,hb⟩ := (bounds hs).2 h
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  exact le_trans (by linarith : sigma2 n s - scale n s ≤ -(1 - term n s)) (neg_le_abs _)

theorem term_le (hs : 0 < 1+(n:ℝ)*s) (hj : j ≤ n) : term j s ≤ largest n s := by
  rcases le_total 0 s with h|h
  · apply le_max_of_le_left
    exact one_div_le_one_div_of_le one_pos
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h))) |>.trans_eq
        (one_div_one)
  apply le_max_of_le_right
  have he := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ n) h
  exact one_div_le_one_div_of_le (sq_pos_of_pos hs)
    (pow_le_pow_left₀ hs.le (add_le_add_left he _) _)

theorem error_le (hs : 0 < 1+(n:ℝ)*s) :
    |sigma2 n s - scale n s| ≤ largest n s := by
  refine (error hs).trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [show term n s ≤ largest n s from le_max_right _ _]
  linarith only [term_pos hs,show 1 ≤ largest n s from le_max_left _ _]

theorem largest_isMax (hs : 0 < 1+(n:ℝ)*s) :
    IsGreatest ((fun j => term j s) '' Iic n) (largest n s) := by
  refine ⟨?_,?_⟩
  · rcases le_total 1 (term n s) with h|h
    · exact ⟨n,mem_Iic.mpr le_rfl,(max_eq_right h).symm⟩
    exact ⟨0,Nat.zero_le _,by rw [largest,max_eq_left h]; simp [term]⟩
  rintro _ ⟨j,hj,rfl⟩
  exact term_le hs hj

end Planar.TA
