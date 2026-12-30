import Z9RPair
import JANat
import JASample
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9U
open ND Dimension Z9R ProbabilityTheory
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c d t u v z : ℝ} {R : ℝ → ℝ}


/-- The gamma density on the open half-line. -/
def g (n : ℕ) (t : ℝ) := HD.w (n-1) t / ((n-1).factorial:ℝ)
def r (n : ℕ) (t : ℝ) := HD.w n t / (n.factorial:ℝ)

theorem g_cont (n : ℕ) : Continuous (g n) := (HD.w_cont _).div_const _
theorem r_cont (n : ℕ) : Continuous (r n) := (HD.w_cont _).div_const _

theorem gamma_cdf (hn : 0 < n) (hx : 0 < x) : cdf (JA.law n) x = HD.F n x := by
  rw [cdf_eq_real,Measure.real]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ,JA.law_succ,(HR.gamma_low m hx).1,ENNReal.toReal_ofReal]
  simp only [HD.F,Nat.add_sub_cancel]
  exact div_nonneg (HD.G_pos m hx).le (by positivity)

theorem gamma_zero (hn : 0 < n) : cdf (JA.law n) 0 = 0 := by
  have hn' : (0:ℝ) < n := by positivity
  have he : JA.law n (Iic 0) = 0 :=
    measure_mono_null (fun _ hx => not_lt.mpr hx) (ae_iff.mp (JA.law_positive hn'))
  rw [cdf_eq_real,Measure.real,he,ENNReal.toReal_zero]

theorem gamma_step (hn : 0 < n) (hx : 0 < x) :
    cdf (JA.law n) x = HD.G n x / (n.factorial:ℝ) + r n x := by
  rw [gamma_cdf hn hx,HD.F,r]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [HD.G_succ m hx.le,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.succ_sub_one,Nat.succ_eq_add_one]
  field_simp
  ring

theorem G_shift (n : ℕ) (ha : 0 < a+d) (hab : a ≤ b) :
    (∫ t in Ioc a b, HD.w n (t+d)) = HD.G n (b+d) - HD.G n (a+d) := by
  have hb : 0 < b+d := ha.trans_le (add_le_add_right hab _)
  rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_add_right,
    HD.G,HD.G,←intervalIntegral.integral_of_le hb.le,←intervalIntegral.integral_of_le ha.le]
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((HD.w_cont n).intervalIntegrable (μ:=volume) 0 (a+d)) ((HD.w_cont n).intervalIntegrable (μ:=volume) (a+d) (b+d))
  linarith

theorem gamma_shift (hn : 0 < n) (ha : 0 < a+d) (hab : a ≤ b) :
    (∫ t in Ioc a b, g n (t+d)) = cdf (JA.law n) (b+d) - cdf (JA.law n) (a+d) := by
  have hb : 0 < b+d := by linarith
  simp only [g,integral_div,G_shift _ ha hab,gamma_cdf hn ha,gamma_cdf hn hb,HD.F,sub_div]

theorem gamma_lift (hn : 0 < n) (ha : 0 < a) (hd : 0 < d) :
    (∫ t in Ioc 0 a, r n (t+d)) + r n (a+d) ≤ cdf (JA.law n) (a+d) := by
  rw [gamma_step hn (add_pos ha hd)]
  apply add_le_add_right
  unfold r
  rw [integral_div,G_shift _ (by simpa using hd) ha.le,zero_add]
  exact div_le_div_of_nonneg_right (sub_le_self _ (HD.G_pos _ hd).le) (by positivity)

end Planar.Z9U
