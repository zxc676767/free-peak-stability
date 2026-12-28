import JHNormal
import QEVariance

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem pow_int (k : ℕ) : Integrable (fun x => x^k * TG.G x) := by
  rw [TG.G_eq]
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ)<1/2) (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (-1:ℝ)<k)

theorem half_int (k : ℕ) : Integrable (fun x => x^k) half := by
  rw [half,integrable_map_measure (by fun_prop) (by fun_prop)]
  apply (QE.normal_pow_int k).mono (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  simp [Real.norm_eq_abs,abs_pow]

theorem abs_formula (k : ℕ) :
    (∫ x, |x|^k * TG.G x) = 2 * ∫ x in Ioi (0:ℝ), x^k * TG.G x := by
  let f := fun x : ℝ => |x|^k * TG.G x
  have hi : Integrable f := by
    apply (pow_int k).mono (Continuous.aestronglyMeasurable (by unfold f;rw [TG.G_eq];fun_prop))
    filter_upwards with x
    simp [f,Real.norm_eq_abs,abs_mul,abs_pow]
  have e : (∫ x in Iic (0:ℝ), f x) = ∫ x in Ioi (0:ℝ), f x := by
    rw [integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi,← integral_neg_eq_self ((Iio (0:ℝ)).indicator f) volume]
    apply integral_congr_ae
    filter_upwards with x
    simp [indicator,f,TG.G_neg]
  have e' : (∫ x in Ioi (0:ℝ), f x) = ∫ x in Ioi (0:ℝ), x^k * TG.G x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact congrArg (fun y => y^k * TG.G x) (abs_of_pos hx)
  change (∫ x, f x) = _
  rw [← setIntegral_univ,← Set.Iic_union_Ioi (a:=(0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    e,e',two_mul]

theorem cube_tail : (∫ x in Ioi (0:ℝ), x^3 * TG.G x) = 2 := by
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => -(t^2+2)*TG.G t) (x^3*TG.G x) x := by
    convert ((((hasDerivAt_id' x).pow 2).add_const 2).neg).mul (TG.G_deriv x) using 1
    ring
  have ht : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hm := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have he : Tendsto (fun x : ℝ => -(x^2+2)*TG.G x) atTop (𝓝 0) := by
    convert ((hm.const_mul (-2)).sub (TG.G_limit.const_mul 2)) using 2
    · unfold TG.G; simp only [Function.comp_apply,pow_one,neg_div];ring
    · ring
  simpa only [TG.G_zero,zero_pow (by decide : 2 ≠ 0),zero_add,mul_one,zero_sub,neg_neg]
    using integral_Ioi_of_hasDerivAt_of_tendsto' hd (pow_int 3).integrableOn he

end Planar.JH
