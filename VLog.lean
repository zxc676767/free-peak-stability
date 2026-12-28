import VSharp
import BLGauges
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {m : ℝ} {f : Space n → ℝ}

theorem coeff_log (hn : 0 < n) : coeff n 0 = 1 / ((n-1).factorial : ℝ) := by
  have hf : n.factorial = n*(n-1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  rw [coeff, BL.mu_log, BL.sigma_log, BL.linear_moment, hf, Nat.cast_mul]
  field_simp
  ring

theorem peak_log (n : ℕ) :
    peak n 0 = (n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ) := by
  have hc : TS.center n 0 = n := by simp [TS.center,BP.time,TA.scale]
  rw [peak,ref,flat,high_zero,BL.linear_moment,hc,mul_comm]
  simp [T]

theorem errorV_log (f : Space n → ℝ) : errorV 0 f = (n:ℝ) - BL.variance f := by
  rw [errorV,BL.sigma_log]

theorem exact_log (h : Law 0 f) (hn : 0 < n) :
    BL.variance f ≤ n ∧
    (BL.variance f = n ↔
      ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * (n.factorial:ℝ) = 1 ∧
        f = TD.gauge 0 (M f) K z) := by
  simpa only [BL.sigma_log, BL.linear_moment] using exact_gauge h hn (by simp)

theorem constant_log (hn : 0 < n) :
    constant n 0 = ((n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ)) *
      root n (n-1).factorial := by
  rw [constant,peak_log,coeff_log hn,one_div,Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity),inv_inv,root]

theorem log_scale (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ((n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ)) * root n ((n-1).factorial * ε) =
      constant n 0 * root n ε := by
  rw [constant_log hn,mul_assoc,root,root,root,Real.mul_rpow (by positivity) hε.le]

/-- The logarithmic case, including any nonempty class of allowed positive peaks. -/
theorem sharp_log (hn : 0 < n) (P : ℝ → Prop) (hm : 0 < m) (hp : P m) :
    IsEquivalent (𝓝[>] (0:ℝ)) (fun ε => modulus n 0 ε P) (fun ε =>
      ((n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ)) * root n ((n-1).factorial * ε)) := by
  have hc : 0 < constant n 0 := constant_pos hn (by simp)
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := (sharp hn (s:=0) (by simp) P hm hp).div_const (constant n 0)
    rw [div_self hc.ne'] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := hε
    rw [Pi.div_apply, log_scale hn he,div_div,mul_comm]
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  rw [log_scale hn he]
  exact (mul_pos hc (root_pos n he)).ne'

theorem log_stability (hn : 0 < n) :
    IsEquivalent (𝓝[>] (0:ℝ))
      (fun ε => sSup {v : ℝ | ∃ f : Space n → ℝ, Law 0 f ∧
        (n:ℝ) - BL.variance f ≤ ε ∧ TD.dist 0 f = v})
      (fun ε => ((n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ)) *
        root n ((n-1).factorial * ε)) := by
  simpa only [modulus,attainable,true_and,errorV_log] using
    sharp_log hn (fun _ => True) one_pos trivial

end Planar.V
