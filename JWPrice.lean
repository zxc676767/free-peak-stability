import JWRadial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
/-- Absolute facet cost for a constant displacement d and slope l. -/
def fee (d l : ℝ) := ∫ t in Ioi (0:ℝ), |d*pdf 2 t - 3*l*pdf 3 t|

theorem fee_formula (d l : ℝ) : fee d l =
    ∫ t in Ioi (0:ℝ), pdf 2 t * |d-t*l| := by
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have eq : d*pdf 2 t - 3*l*pdf 3 t = pdf 2 t * (d-t*l) := by
    norm_num [pdf,Nat.factorial]
    ring
  dsimp only
  rw [eq,abs_mul,abs_of_nonneg]
  unfold pdf
  have htp : 0 < t := ht
  positivity

theorem price (x d l : ℝ) : |(2*cdf 2 x-1)*d-3*(2*cdf 3 x-1)*l| ≤ fee d l := by
  let f := fun t => d*pdf 2 t-3*l*pdf 3 t
  let ν := volume.restrict (Ioi (0:ℝ))
  have hi (i : ℕ) : Integrable (pdf i) ν := pdf_int i
  have hf : Integrable f ν := ((hi 2).const_mul d).sub ((hi 3).const_mul (3*l))
  have hg : Integrable ((Ioc 0 x).indicator f) ν := hf.indicator measurableSet_Ioc
  have he : (∫ t, 2*(Ioc 0 x).indicator f t - f t ∂ν) =
      (2*cdf 2 x-1)*d-3*(2*cdf 3 x-1)*l := by
    rw [integral_sub (hg.const_mul _) hf,integral_const_mul,integral_indicator measurableSet_Ioc]
    have fp : ∀ μ : Measure ℝ, Integrable (pdf 2) μ → Integrable (pdf 3) μ →
        (∫ t, f t ∂μ) = d*(∫ t, pdf 2 t ∂μ) - 3*l*(∫ t, pdf 3 t ∂μ) := by
      intro μ h2 h3
      unfold f
      rw [integral_sub (h2.const_mul _) (h3.const_mul _),integral_const_mul,integral_const_mul]
    rw [fp _ (hi 2).integrableOn (hi 3).integrableOn,fp ν (hi 2) (hi 3)]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      pdf_mass,pdf_mass]
    unfold cdf
    ring
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioc 0 x
  · rw [indicator_of_mem h,two_mul,add_sub_cancel_right]
  · rw [indicator_of_not_mem h,mul_zero,zero_sub,abs_neg]
end Planar.JW
