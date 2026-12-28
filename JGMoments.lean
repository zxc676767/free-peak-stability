import JGDensity
import JGShift
import JHRaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem law_int (hn : 0 < n) (h : k ≤ n) (g : Vec k → ℝ) :
    (∫ x, g x ∂law h) = (∫ x, g x * tail n k x ∂raw k) / JH.F n n := by
  rw [law_raw hn h,integral_withDensity_eq_integral_toReal_smul
      ((tail_meas n k).div_const _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (tail_mem n x).1 (F_pos hn).le),smul_eq_mul]
  ring

theorem law_power (hk : 0 < k) (h : k ≤ n) (j : ℕ) :
    (∫ x, (S k x)^j ∂law h) =
      ((k+j-1).factorial:ℝ) / ((k-1).factorial:ℝ) * JH.F (n+j) n / JH.F n n := by
  rw [law_int (hk.trans_le h) h]
  have hs := shift hk j ((F_mono (n-k)).measurable.comp
    (measurable_const.sub measurable_id : Measurable (fun x : ℝ => (n:ℝ)-x)))
  simp only [Function.comp_apply,id_eq] at hs
  unfold tail
  rw [hs,tail_mass,show k+j+(n-k)=n+j by omega]

theorem law_first (hk : 0 < k) (h : k ≤ n) :
    (∫ x, S k x ∂law h) = ((k:ℝ)/n) * ∫ z, S n z ∂JH.cond n := by
  have hn := hk.trans_le h
  have E := law_power hk h 1
  have E' := law_power hn le_rfl 1
  have H (m : ℕ) (hm : 0 < m) : (m.factorial:ℝ) / ((m-1).factorial:ℝ) = m := by
    cases m with
    | zero => contradiction
    | succ m => rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel];field_simp
  simp only [pow_one,law_self,Nat.add_sub_cancel,H _ hk,H _ hn] at E E'
  rw [E,E']
  field_simp [(F_pos hn).ne']
  all_goals ring

theorem law_second (hk : 0 < k) (h : k ≤ n) :
    (∫ x, S k x ^ 2 ∂law h) =
      (k:ℝ)*(k+1)/(n*(n+1)) * ∫ z, S n z ^ 2 ∂JH.cond n := by
  have hn := hk.trans_le h
  have E := law_power hk h 2
  have E' := law_power hn le_rfl 2
  have H (m : ℕ) (hm : 0 < m) :
      ((m+2-1).factorial:ℝ) / ((m-1).factorial:ℝ) = m*(m+1:ℝ) := by
    rw [show m+2-1=m+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have he : m.factorial = m*(m-1).factorial := by cases m <;> [contradiction;apply Nat.factorial_succ]
    rw [he,Nat.cast_mul]
    field_simp
    ring
  rw [H _ hk] at E
  rw [H _ hn,law_self] at E'
  rw [E,E']
  field_simp [(F_pos hn).ne']
  all_goals ring

end Planar.JG
