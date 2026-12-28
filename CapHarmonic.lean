import CapPolynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The first omitted coefficient in the finite cap series. A linear
bound for the sum of reciprocal squares suffices for eventual negativity
of its second derivative, without any uniform Taylor estimate. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.Cap

def harmonicA (n : ℕ) (p : ℝ) : ℝ := ∑ j ∈ Finset.range n, 1/(p+(j+1:ℝ))
def harmonicB (n : ℕ) (p : ℝ) : ℝ := ∑ j ∈ Finset.range n, (1/(p+(j+1:ℝ)))^2

variable {p : ℝ}

theorem cap_coeff_top (n : ℕ) (p : ℝ) :
    coeff n (n+1) p = p * falling n p / ((n+1).factorial:ℝ) := by
  rw [coeff,Finset.prod_range_succ,add_sub_cancel_right,mul_comm _ p,falling]

theorem falling_range (n : ℕ) (p : ℝ) :
    falling n p = ∏ j ∈ Finset.range n, (p+(j+1:ℝ)) := by
  rw [falling_product,← Nat.Ico_succ_right,Finset.prod_Ico_eq_prod_range,Nat.succ_sub_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]

theorem cap_factor_pos (hp : -1 < p) (j : ℕ) : 0 < p+(j+1:ℝ) := by
  linarith only [hp,Nat.cast_nonneg (α:=ℝ) j]

theorem cap_falling_pos (hp : -1 < p) (n : ℕ) : 0 < falling n p := by
  rw [falling_range]
  exact Finset.prod_pos (fun j _ => cap_factor_pos hp j)

theorem falling_deriv (hp : -1 < p) (n : ℕ) :
    HasDerivAt (falling n) (falling n p * harmonicA n p) p := by
  induction n with
  | zero => simpa [falling,harmonicA] using (hasDerivAt_const p (1:ℝ))
  | succ n ih =>
    have h : falling (n+1) = fun x => falling n x * (x+(n+1:ℝ)) := by
      ext x
      rw [falling_range,falling_range,Finset.prod_range_succ]
    rw [h,show harmonicA (n+1) p = harmonicA n p + 1/(p+(n+1:ℝ))
      by rw [harmonicA,harmonicA,Finset.sum_range_succ]]
    convert ih.mul ((hasDerivAt_id' p).add_const (n+1:ℝ)) using 1
    have hd := (cap_factor_pos hp n).ne'
    field_simp
    ring

theorem harmonicA_deriv (hp : -1 < p) (n : ℕ) :
    HasDerivAt (harmonicA n) (-harmonicB n p) p := by
  rw [harmonicB,← Finset.sum_neg_distrib]
  refine HasDerivAt.sum (A:=fun (j : ℕ) (x : ℝ) => 1/(x+(j+1:ℝ))) ?_
  intro i _
  simpa only [one_div,inv_pow,neg_div,one_mul,neg_mul,mul_one] using
    (((hasDerivAt_id' p).add_const (i+1:ℝ)).inv (cap_factor_pos hp i).ne')

theorem cap_coeff_slope (hp : -1 < p) (n : ℕ) :
    deriv (coeff n (n+1)) p = (falling n p * (1 + p * harmonicA n p)) /
        ((n+1).factorial:ℝ) := by
  have hd := (((hasDerivAt_id' p).mul (falling_deriv hp n)).div_const
    ((n+1).factorial:ℝ)).deriv
  rw [show coeff n (n+1) = _ from funext (cap_coeff_top n),hd]
  ring

theorem cap_coeff_second (hp : -1 < p) (n : ℕ) :
    deriv (deriv (coeff n (n+1))) p =
      falling n p * (2*harmonicA n p + p*(harmonicA n p^2-harmonicB n p)) /
        ((n+1).factorial:ℝ) := by
  have he : deriv (coeff n (n+1)) =ᶠ[𝓝 p] fun x =>
      falling n x * (1 + x * harmonicA n x) / ((n+1).factorial:ℝ) := by
    filter_upwards [lt_mem_nhds hp] with x hx
    exact cap_coeff_slope hx n
  have hd := (((falling_deriv hp n).mul (((hasDerivAt_id' p).mul
    (harmonicA_deriv hp n)).const_add 1)).div_const ((n+1).factorial:ℝ)).deriv
  rw [he.deriv_eq,hd]
  ring

theorem harmonicB_bound (hp : -1 < p) (n : ℕ) :
    harmonicB n p ≤ 1/(p+1) * harmonicA n p := by
  unfold harmonicA harmonicB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  have ht := cap_factor_pos hp j
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by linarith only [hp])
      (by linarith only [Nat.cast_nonneg (α:=ℝ) j])) (one_div_nonneg.mpr ht.le)

theorem harmonicA_bound (hp : -1 < p) (hn : p < 0) (n : ℕ) :
    Real.log (n+1:ℝ) ≤ harmonicA n p := by
  induction n with
  | zero => simp [harmonicA]
  | succ n ih =>
    rw [Nat.cast_succ,show harmonicA (n+1) p = harmonicA n p + 1/(p+(n+1:ℝ))
      by rw [harmonicA,harmonicA,Finset.sum_range_succ]]
    have ht : 0 < (n+1:ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos (add_pos ht zero_lt_one) ht)
    rw [Real.log_div (add_pos ht zero_lt_one).ne' ht.ne',
      add_div,div_self ht.ne'] at hlog
    have he := one_div_le_one_div_of_le (cap_factor_pos hp n) (show p+(n+1:ℝ) ≤ n+1 by
      linarith only [hn])
    linarith only [hlog,he,ih]

theorem harmonicA_large (hp : -1 < p) (hn : p < 0) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, r < harmonicA n p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp r)
  filter_upwards [eventually_ge_atTop N] with n h
  have h' : Real.exp r < n + (1:ℝ) := by
    linarith only [hN,show (N:ℝ) ≤ n by exact_mod_cast h]
  exact (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < n+1)).mpr h' |>.trans_le
    (harmonicA_bound hp hn n)

theorem coeff_second_eventually_neg {p : ℝ} (hp : p ∈ Ioo (-1:ℝ) 0) :
    ∀ᶠ n : ℕ in atTop, deriv (deriv (coeff n (n+1))) p < 0 := by
  filter_upwards [harmonicA_large hp.1 hp.2 (1/(p+1)+2/(-p))] with n h
  have ht := neg_pos.mpr hp.2
  have h₁ : 0 < p+1 := by linarith only [hp.1]
  have hA : 0 < harmonicA n p := lt_trans (by positivity) h
  have hB := harmonicB_bound hp.1 n
  have h' : 2/(-p) < harmonicA n p - 1/(p+1) := by linarith only [h]
  have h'' := (div_lt_iff₀ ht).mp h'
  have hneg : 2*harmonicA n p + p*(harmonicA n p^2-harmonicB n p) < 0 := by
    linarith only [mul_lt_mul_of_pos_right h'' hA,
      mul_le_mul_of_nonpos_left hB hp.2.le]
  rw [cap_coeff_second hp.1 n]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (cap_falling_pos hp.1 n) hneg)
    (by positivity)

end Planar.Cap
