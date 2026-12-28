import HDGamma

/-! Exact recurrence for the distance from the lower cutoff. It
controls the first three moments without a moving-domain limit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD
variable {a : ℝ} {n k : ℕ}

def g (n k : ℕ) (a x : ℝ) := w n x * (a-x)^k
def L (n k : ℕ) (a : ℝ) := (∫ x in Ioc (0:ℝ) a, g (n-1) k a x) / G (n-1) a

theorem g_cont (n k : ℕ) (a : ℝ) : Continuous (g n k a) :=
  (w_cont n).mul (by fun_prop)

theorem g_int (n k : ℕ) (a : ℝ) : IntegrableOn (g n k a) (Ioc (0:ℝ) a) :=
  (g_cont _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem L_nonneg (n k : ℕ) (ha : 0 < a) : 0 ≤ L n k a := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioc ?_) (G_pos _ ha).le
  intro x hx
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem L_zero (n : ℕ) (ha : 0 < a) : L n 0 a = 1 := by
  simp only [L,g,pow_zero,mul_one]
  exact div_self (G_pos _ ha).ne'

theorem g_step (n k : ℕ) (a x : ℝ) :
    HasDerivAt (g (n+1) (k+1) a) (g n (k+2) a x +
      ((n:ℝ)+1-a+((k:ℝ)+1))*g n (k+1) a x - ((k:ℝ)+1)*a*g n k a x) x := by
  have hd := (w_deriv n x).mul (((hasDerivAt_id' x).const_sub a).pow (k+1))
  convert hd using 1
  simp only [g, w_exp n, Nat.cast_succ, Nat.add_sub_cancel,pow_succ]
  ring

theorem L_step (hn : 0 < n) (ha : 0 < a) (k : ℕ) :
    L n (k+2) a + ((n:ℝ)-a+((k:ℝ)+1))*L n (k+1) a = ((k:ℝ)+1)*a*L n k a := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    let b := (n:ℝ)+1-a+((k:ℝ)+1)
    let c := ((k:ℝ)+1)*a
    have hc : Continuous (fun x => g n (k+2) a x + b*g n (k+1) a x - c*g n k a x) :=
      ((g_cont _ _ _).add (continuous_const.mul (g_cont _ _ _))).sub
        (continuous_const.mul (g_cont _ _ _))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => g_step n k a x) (hc.intervalIntegrable 0 a)
    have hi : IntegrableOn (fun x => g n (k+2) a x + b*g n (k+1) a x) (Ioc 0 a) :=
      (g_int _ _ _).add ((g_int _ _ _).const_mul _)
    rw [intervalIntegral.integral_of_le ha.le,
      integral_sub hi ((g_int _ _ _).const_mul c),
      integral_add (g_int _ _ _) ((g_int _ _ _).const_mul b),integral_const_mul,
      integral_const_mul,show g (n+1) (k+1) a a = 0 by simp [g],
      show g (n+1) (k+1) a 0 = 0 by simp [g,w],sub_zero,sub_eq_zero] at he
    simp only [L,Nat.add_sub_cancel,Nat.cast_succ,← mul_div_assoc,← add_div]
    exact congrArg (fun z => z / G n a) he

end Planar.HD
