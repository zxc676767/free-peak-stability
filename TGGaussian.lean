import TGBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian normalizing integral, symmetry and first moments on the
whole real line and on every upper half-line. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.TG

theorem G_eq : G = fun x : ℝ => Real.exp (-(1/2)*x^2) := by
  ext x
  unfold G
  congr 1
  ring

theorem G_int : Integrable G := by
  rw [G_eq]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem G_first : Integrable (fun y => y * G y) := by
  rw [G_eq]
  exact integrable_mul_exp_neg_mul_sq (by norm_num)

theorem K_eq : K = Real.sqrt (2 * Real.pi) := by
  rw [K,G_eq,integral_gaussian]
  congr 1
  ring

theorem K_pos : 0 < K := by rw [K_eq]; positivity

theorem mean_zero : (∫ y, y * G y) = 0 := by
  have hh := integral_neg_eq_self (fun y => y * G y) volume
  simp only [G_neg,neg_mul,integral_neg] at hh
  linarith

theorem tail (x : ℝ) : (∫ y in Ioi x, y * G y) = G x := by
  have hd (y : ℝ) (_ : y ∈ Ici x) : HasDerivAt (fun t => -G t) (y*G y) y := by
    simpa only [neg_mul,neg_neg] using (G_deriv y).neg
  simpa only [neg_zero,zero_sub,neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd G_first.integrableOn G_limit.neg

theorem H_tail (x : ℝ) : K - H x = ∫ t in Ioi x, G t := by
  rw [K,H,← setIntegral_univ,← Set.Iic_union_Ioi (a:=x),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi G_int.integrableOn
      G_int.integrableOn,add_sub_cancel_left]

theorem H_neg (x : ℝ) : H (-x) = K-H x := by
  rw [H_tail,H,integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi,← integral_neg_eq_self ((Iio (-x)).indicator G) volume]
  apply integral_congr_ae
  filter_upwards with t
  simp [indicator,G_neg]

theorem H_zero : H 0 = K/2 := by
  have h := H_neg 0
  rw [neg_zero] at h
  linarith

theorem H_limit : Tendsto H atTop (𝓝 K) := by
  have h := tendsto_setIntegral_of_monotone (s:=fun x : ℝ => Iic x)
    (fun _ => measurableSet_Iic) (fun _ _ h => Iic_subset_Iic.mpr h) G_int.integrableOn
  have hu : (⋃ n : ℝ, Iic n) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,mem_Iic.mpr le_rfl⟩
  rw [hu,setIntegral_univ] at h
  exact h

end Planar.TG
