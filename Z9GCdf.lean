import JHCdf
import Z7LGamma
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}

open JA

theorem cdf_eq (hn : 0 < n) (x : ℝ) : cdf (law n) x = JH.F n x := by
  rw [cdf_eq_real,law_cube hn,← JH.S_cube, map_measureReal_apply (JH.S_meas n) measurableSet_Iic]
  rfl

theorem factorial_pred (hn : 0 < n) :
    (n.factorial : ℝ) = (n:ℝ)*(n-1).factorial := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]

theorem recurrence (hn : 0 < n) (hx : 0 < x) :
    JH.F n x = (HD.G n x + HD.w n x)/(n.factorial:ℝ) := by
  rw [JH.F_eq hn hx,HD.F]
  conv_rhs =>
    lhs
    lhs
    rw [← Nat.sub_add_cancel hn]
    rw [HD.G_succ _ hx.le,Nat.sub_add_cancel hn]
  rw [sub_add_cancel,factorial_pred hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  have hn' : (0:ℝ) < n := by positivity
  field_simp
  ring

theorem succ_cdf (n : ℕ) (hx : 0 < x) :
    JH.F (n+1) x = HD.G n x/(n.factorial:ℝ) := by
  rw [JH.F_eq (Nat.succ_pos _) hx,HD.F]
  rfl

theorem cdf_drop (hn : 0 < n) (hx : 0 < x) :
    cdf (law n) x - cdf (law ((n:ℝ)+1)) x = HD.w n x/(n.factorial:ℝ) := by
  rw [← Nat.cast_succ,cdf_eq hn,cdf_eq (Nat.succ_pos _),recurrence hn hx,succ_cdf _ hx,add_div,
    add_sub_cancel_left]

def cut (n : ℕ) (x : ℝ) : ℝ := HD.w n x * Real.sqrt n / n.factorial

theorem tail (n : ℕ) (x : ℝ) :
    (∫ _u in Ioi x, (1:ℝ) ∂law n) = 1-cdf (law n) x := by
  rw [setIntegral_const,smul_eq_mul,mul_one,← compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,cdf_eq_real]

theorem integral_cut (hn : 0 < n) (hx : 0 < x) :
    (∫ u in Ioi x, (u-n)/Real.sqrt n ∂law n) = cut n x := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hn'
  have hi : Integrable (fun u => u) (law n) := by simpa using raw_int hn' 1
  have he : (∫ u in Ioi x, u ∂law n) = n * (1-cdf (law ((n:ℝ)+1)) x) := by
    have h := Z7.bias hn' ((Ioi x).indicator (fun _ => (1:ℝ)))
    have e : (fun t => t * (Ioi x).indicator (fun _ => (1:ℝ)) t) =
        (Ioi x).indicator (fun t => t) := by
      ext t
      by_cases ha : x < t <;> simp [ha]
    rw [e,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi] at h
    rw [← Nat.cast_succ,tail] at h
    rw [←Nat.cast_succ]; exact h
  rw [integral_div,integral_sub hi.integrableOn (integrable_const _),he,setIntegral_const,
    smul_eq_mul,← compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,← cdf_eq_real,
    show (n:ℝ) * (1-cdf (law ((n:ℝ)+1)) x) - (1-cdf (law n) x)*n =
      n * (cdf (law n) x - cdf (law ((n:ℝ)+1)) x) by ring,cdf_drop hn hx,cut]
  field_simp
  linear_combination -HD.w n x * n.factorial * Real.sq_sqrt hn'.le

end Planar.Z9G