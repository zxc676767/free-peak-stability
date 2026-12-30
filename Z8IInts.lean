import Z8ITaylor
import Z8IBool
noncomputable section
open Set
namespace Planar.Z8I
open QC TG
set_option maxHeartbeats 900000
variable {n : ℕ} {a x y : ℝ} {j F : ℤ}

theorem oddprod_pos (n : ℕ) : 0 < oddprod n := by
  induction n with
  | zero => simp [oddprod]
  | succ n ih => rw [oddprod]; positivity

theorem den_pos (n : ℕ) : 0 < (den n:ℝ) := by
  have ho := oddprod_pos n
  unfold den
  positivity

theorem den_cast (n : ℕ) : (den (n+1):ℝ) =
    (den n:ℝ)*(32000000*((n:ℝ)+1)*(2*((n:ℝ)+1)+1)) := by
  rw [den,den,Nat.factorial_succ,oddprod]
  push_cast
  rw [pow_succ]
  ring

theorem term_cast (j : ℤ) (n : ℕ) :
    (den (n+1):ℝ) * term (n+1) ((j:ℝ)/4000) =
      (-1:ℝ)^(n+1)*j^(2*(n+1)+1)*(oddprod n:ℝ) := by
  rw [term,den,oddprod]
  push_cast
  rw [div_pow,pow_succ (4000:ℝ) (2*(n+1)),pow_mul,
    show (32000000:ℝ) = 2*4000^2 by norm_num, mul_pow]
  field_simp
  ring

theorem num_cast (j : ℤ) (n : ℕ) :
    (num j n:ℝ) = (den n:ℝ)*primitive n ((j:ℝ)/4000) := by
  induction n with
  | zero =>
    norm_num [num,den,primitive,term,oddprod]
    ring
  | succ n ih =>
    have h : primitive (n+1) ((j:ℝ)/4000) =
        primitive n ((j:ℝ)/4000) + term (n+1) ((j:ℝ)/4000) := by
      rw [primitive,primitive,Finset.sum_range_succ _ (n+1)]
    rw [h,mul_add,term_cast,den_cast,num]
    push_cast
    rw [ih]
    ring

end Planar.Z8I