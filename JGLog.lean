import JGMoments
import JGPeak

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def logP (n k : ℕ) (x : Vec k) := Real.log (tail n k x)

theorem logP_meas (n k : ℕ) : Measurable (logP n k) := (tail_meas _ _).log

theorem log_power (hn : 0 < n) (h : k ≤ n) {j : ℕ} (hj : 0 < j) :
    Integrable (fun x => logP n k x ^ j) (law h) := by
  rw [law_raw hn h,integrable_withDensity_iff_integrable_smul'
      ((tail_meas n k).div_const _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_const ((j:ℝ)^j / Real.exp j / JH.F n n)).mono' ?_ ?_
  · exact (((tail_meas n k).div_const _).ennreal_ofReal.ennreal_toReal.smul
      ((logP_meas n k).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  have ht := div_nonneg (tail_mem n x).1 (F_pos hn).le
  rw [Real.norm_eq_abs,ENNReal.toReal_ofReal ht,smul_eq_mul,abs_mul,abs_of_nonneg ht,abs_pow,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (weighted_log_le hj (tail_mem n x)) (F_pos hn).le

theorem log_int (hn : 0 < n) (h : k ≤ n) : Integrable (logP n k) (law h) := by
  simpa using log_power hn h (show 0 < 1 by decide)

theorem log_second (hn : 0 < n) (h : k ≤ n) :
    (∫ x, logP n k x ^ 2 ∂law h) ≤ 4 / Real.exp 2 / JH.F n n := by
  rw [law_int hn h]
  apply div_le_div_of_nonneg_right _ (F_pos hn).le
  have he : ∀ x, (logP n k x)^2 * tail n k x ≤ 4 / Real.exp 2 := by
    intro x
    rw [mul_comm]
    simpa [logP,sq_abs,show (2:ℝ)^2 = 4 by norm_num] using weighted_log_le (by decide : 0 < 2) (tail_mem n x)
  have hm : Measurable (fun x => (logP n k x)^2 * tail n k x) :=
    ((logP_meas n k).pow_const _).mul (tail_meas n k)
  have hi : Integrable (fun x => (logP n k x)^2 * tail n k x) (raw k) :=
    (integrable_const (4/Real.exp 2)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (tail_mem n x).1)];exact he x)
  exact (integral_mono hi (integrable_const _) he).trans_eq (by simp)

end Planar.JG
