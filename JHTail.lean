import JHTruncated

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def q (a u : ℝ) := Real.exp (-u-u^2/(2*a^2))
def j (a : ℝ) (k : ℕ) := ∫ u in Ioi (0:ℝ), q a u*u^k

theorem q_limit (u : ℝ) : Tendsto (fun a => q a u) atTop (𝓝 (Real.exp (-u))) := by
  have ht : Tendsto (fun a : ℝ => 2*a^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
  simpa only [sub_zero,q] using ((ht.const_div_atTop (u^2)).const_sub (-u)).rexp

theorem q_le (a u : ℝ) : q a u ≤ Real.exp (-u) :=
  Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem j_limit (k : ℕ) : Tendsto (fun a => j a k) atTop (𝓝 (k.factorial:ℝ)) := by
  rw [← HD.w_total]
  unfold j
  apply tendsto_integral_filter_of_dominated_convergence (HD.w k) _ _ (HD.w_int k)
  · exact Eventually.of_forall fun u => (q_limit u).mul_const (u^k)
  · exact Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by unfold q; fun_prop)
  filter_upwards with a
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp : 0 < u := hu
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < q a u * u^k by unfold q; positivity)]
  exact mul_le_mul_of_nonneg_right (q_le a u) (by positivity)

theorem tail_kernel (a x : ℝ) (ha : 0 < a) :
    TG.G (-a-x) = TG.G (-a)*q a (a*x) := by
  rw [TG.G,TG.G,q,← Real.exp_add]
  congr 1
  field_simp
  ring

theorem tail_change (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x in Iic (-a), f (a*(-a-x))*TG.G x) =
      TG.G (-a) * (a⁻¹ * ∫ u in Ioi (0:ℝ), q a u * f u) := by
  have hs := integral_comp_mul_left_Ioi (fun u => q a u * f u) 0 ha
  rw [mul_zero,smul_eq_mul] at hs
  rw [← hs,← integral_const_mul,integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self ((Iio (-a)).indicator (fun x => f (a*(-a-x))*TG.G x)) volume (-a)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [indicator,mem_Iio,mem_Ioi,sub_lt_self_iff,sub_sub_cancel,tail_kernel a x ha]
  split <;> ring

end Planar.JH
