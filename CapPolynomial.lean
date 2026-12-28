import CapRadial
import CapSeries

/-! Closed form for the normalized radial integral, with every factor of
the falling factorial visible. -/
noncomputable section
namespace Planar.Cap

def falling (n : ℕ) (p : ℝ) := ∏ i ∈ Finset.range n, (p + n - i)

theorem falling_product (n : ℕ) (p : ℝ) :
    falling n p = ∏ j ∈ Finset.Icc 1 n, (p + (j:ℝ)) := by
  rw [falling,← Nat.Ico_succ_right, Finset.prod_Ico_eq_prod_range,Nat.succ_sub_one,
    ← Finset.prod_range_reflect (fun i : ℕ => p + ((1+i:ℕ):ℝ)) n]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : i ≤ n-1),
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  ring

theorem falling_succ (n : ℕ) (p : ℝ) :
    falling (n+1) p = falling n (p+1) * (p+1) := by
  rw [falling, Finset.prod_range_succ, falling]
  simp_rw [Nat.cast_succ, show p+(n+1:ℝ) = p+1+n by ring,add_sub_cancel_right]

theorem series_succ (n : ℕ) (c p : ℝ) :
    P (n+1) c p = P n c (p+1) + falling (n+1) p / ((n+1).factorial:ℝ) * c^(n+1) := by
  rw [P, Finset.sum_range_succ, P]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff,coeff,Nat.cast_succ,show p+(n+1:ℝ) = p+1+n by ring]

theorem radial_formula (n : ℕ) (c : ℝ) {p : ℝ} (hp : -1 < p) :
    falling n p * radial n c p = (n.factorial:ℝ) * P n c p := by
  induction n generalizing p with
  | zero => simp [P,coeff,falling,radial]
  | succ n ih =>
    rw [series_succ,radial_succ n c hp,falling_succ,mul_add _ (_ ^ _) _,mul_add _ (P n c (p+1)) _]
    have hfac : ((n+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    rw [← mul_assoc ((n+1).factorial:ℝ) (_ / _),mul_div_cancel₀ _ hfac]
    have h : 0 < p+1 := by linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc (n+1:ℝ),
      ← ih (show -1 < p+1 by linarith)]
    field_simp
    ring

end Planar.Cap
