import FHPoly
import JHCdf
import TZSlope
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}


theorem w_pos (n : ℕ) (hx : 0 < x) : 0 < HD.w n x :=
  mul_pos (Real.exp_pos _) (pow_pos hx _)

theorem log_change (n : ℕ) (hx : 0 < x) (hu : 0 ≤ u) :
    HD.w n (x+u) = HD.w n x * Real.exp (n*Real.log (1+u/x)-u) := by
  rw [Real.exp_sub, Real.exp_nat_mul,Real.exp_log (by positivity),HD.w,HD.w,
    neg_add,Real.exp_add,Real.exp_neg u,show x+u = x*(1+u/x) by field_simp,
    mul_pow]
  ring

theorem mode_bound (hn : 0 < n) (hu : 0 ≤ u) :
    HD.w n (n+u) ≤ HD.w n n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [log_change n hn' hu]
  apply mul_le_of_le_one_right (w_pos _ hn').le
  rw [Real.exp_le_one_iff,sub_nonpos,←le_div_iff₀' hn']
  simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1+u/n)

theorem shift_bound (hn : 0 < n) (hx : x = (n:ℝ)-1/3) (hu : 0 ≤ u) :
    HD.w n x * (1 + u * (2/3-u)/(2*n)) ≤ HD.w n (x+u) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < x := by linarith
  have hp' : 0 < (n:ℝ) := by positivity
  rw [log_change n hp hu]
  apply mul_le_mul_of_nonneg_left _ (w_pos _ hp).le
  rw [add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  have he : u * (2/3-u)/(2*n) ≤ (n:ℝ)*(2*(u/x)/(2+u/x))-u := by
    rw [show (n:ℝ)*(2*(u/x)/(2+u/x))-u = u*(2/3-u)/(2*x+u) by
      field_simp;rw [hx];ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hx]
    linarith only [mul_nonneg hu (sq_nonneg (2/3-u))]
  apply add_le_add <;> try exact le_rfl
  exact he.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (FH.log_lower (div_nonneg hu hp.le)) hp'.le) _)

theorem primitive_deriv (n : ℕ) (hx : 0 < x) : HasDerivAt (HD.G n) (HD.w n x) x := by
  have hc := HD.w_cont n
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (intervalIntegral.integral_of_le (show 0 < y from hy).le).symm

theorem mode_step (hn : 0 < n) :
    HD.G n (n+1) - HD.G n n ≤ HD.w n n := by
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨z,hz,he⟩ := TZ.mvt (show (n:ℝ) ≤ n+1 by linarith)
    (fun t ht => primitive_deriv n (hn'.trans_le ht.1))
  rw [he,add_sub_cancel_left,mul_one]
  simpa only [add_sub_cancel] using mode_bound hn (sub_nonneg.mpr hz.1)

def test (n : ℕ) (u : ℝ) : ℝ := u+(u^2-u^3)/(6*n)

theorem test_deriv (n : ℕ) (u : ℝ) : HasDerivAt (test n) (1+u*(2/3-u)/(2*n)) u := by
  have hi := hasDerivAt_id' u
  convert hi.add (((hi.pow 2).sub (hi.pow 3)).div_const (6*n)) using 1
  norm_num
  ring

theorem shift_step (hn : 0 < n) (hx : x = (n:ℝ)-1/3) :
    HD.w n x ≤ HD.G n (x+1) - HD.G n x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < x := by linarith
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) := ((primitive_deriv n (add_pos_of_pos_of_nonneg hp hu.1)).comp u
    ((hasDerivAt_id' u).const_add x)).sub ((test_deriv n u).const_mul (HD.w n x))
  obtain ⟨z,hz,he⟩ := TZ.mvt zero_le_one hd
  simp only [Function.comp_apply,add_zero,sub_zero,mul_one,
    show test n 0 = 0 by simp [test],show test n 1 = 1 by simp [test],mul_zero] at he
  linarith only [he,shift_bound hn hx hz.1]

end Planar.Z9G