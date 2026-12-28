import HDLowFinal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


/-- Unnormalised lower incomplete gamma moments about the unconditional mean. -/
def Q (n k : ℕ) (a : ℝ) := ∫ x in Ioc (0:ℝ) a, w (n-1) x * (x-(n:ℝ))^k

theorem Q_zero (n : ℕ) (a : ℝ) : Q n 0 a = HD.G (n-1) a := by simp [Q,HD.G]

theorem Q_one (hn : 0 < n) (ha : 0 ≤ a) : Q n 1 a = -w n a := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ j =>
    have e (x : ℝ) : w j x * (x-↑(j+1))^1 = w (j+1) x - (↑j+1)*w j x := by
      rw [w_exp]; push_cast; ring
    rw [Q,Nat.add_sub_cancel]
    simp_rw [e]
    rw [integral_sub (w_int_G _ _) ((w_int_G _ _).const_mul _),integral_const_mul]
    change HD.G (j+1) a - _ * HD.G j a = _
    rw [G_succ j ha];ring

theorem Q_succ (hn : 0 < n) (ha : 0 ≤ a) (k : ℕ) :
    Q n (k+2) a = ((k:ℝ)+1) * (Q n (k+1) a + (n:ℝ)*Q n k a)
      - w n a * (a-(n:ℝ))^(k+1) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ j =>
    let N : ℝ := ↑(j+1)
    let C : ℕ → ℝ → ℝ := fun r x => w j x * (x-N)^r
    have hc : ∀ r, Continuous (C r) := fun r => (w_cont _).mul (by fun_prop)
    have hi (r) : IntegrableOn (C r) (Ioc 0 a) :=
      (hc r).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hs (x : ℝ) :
        HasDerivAt (fun y => w (j+1) y * (y-N)^(k+1))
          (((k:ℝ)+1)*(C (k+1) x + N*C k x) - C (k+2) x) x := by
      convert (w_deriv j x).mul (((hasDerivAt_id' x).sub_const N).pow (k+1)) using 1
      simp only [C,N,w_exp j,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
      ring
    have hd : Continuous (fun x => ((k:ℝ)+1)*(C (k+1) x + N*C k x) - C (k+2) x) :=
      (continuous_const.mul ((hc _).add (continuous_const.mul (hc _)))).sub (hc _)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hs x) (hd.intervalIntegrable 0 a)
    have hi' : IntegrableOn (fun x => C (k+1) x + N*C k x) (Ioc 0 a) :=
      (hi _).add ((hi _).const_mul _)
    rw [intervalIntegral.integral_of_le ha,
      integral_sub (hi'.const_mul _) (hi _), integral_const_mul,
      integral_add (hi _) ((hi _).const_mul _),integral_const_mul,
      show w (j+1) 0 = 0 by simp [w], zero_mul,sub_zero] at h
    simp only [Q,Nat.add_sub_cancel]
    unfold C N at h
    linarith only [h]

theorem Q_four (n : ℕ) (a : ℝ) : 0 ≤ Q n 4 a := by
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  have h : 0 < w (n-1) x := mul_pos (Real.exp_pos _) (pow_pos hx.1 _)
  exact mul_nonneg h.le (by positivity)

end Planar.QF
