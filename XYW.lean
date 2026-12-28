import XYZ
import XYRadial

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

theorem tail_pdf (hs : 0<1+2*s) (hy : 0<y) :
    (∫ t in Ioi y, pdf s t ∂pos) = RZ s y ∧
    (∫ t in Ioi y, pdf s t*Z s t ∂pos) = QZ s y := by
  have he (f : ℝ → ℝ) : (∫ t in Ioi y, f t ∂ν s) =
      ∫ t in Ioi y, pdf s t*f t ∂pos := by
    rw [← integral_indicator measurableSet_Ioi,ν_integral,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : y<t <;> simp [indicator,h]
  have hh := tailZ_one hs hy
  rw [he] at hh
  simp only [mul_one] at hh
  exact ⟨hh,(he _).symm.trans (tailZ_bias hs hy)⟩

theorem tail_exp (hy : 0<y) :
    (∫ t in Ioi y, Real.exp (-t) ∂pos) = Real.exp (-y) := by
  rw [pos,JW.pos,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hy.le)]
  exact integral_exp_neg_Ioi _

theorem tailW_one (hs : 0<1+2*s) (hy : 0<y) :
    (∫ _ in {z | hW s y < W s z}, (1:ℝ) ∂unit.prod (ν s)) = RW s y := by
  have hi : Integrable (fun x => Real.exp (-x)) pos := integrableOn_exp_neg_Ioi 0
  have he : (∫ t in Ioi y, 1-cutW s y t ∂ν s) =
      ∫ t in Ioi y, pdf s t - (1+s)*T s y*Real.exp (-t) ∂pos := by
    rw [← integral_indicator measurableSet_Ioi,ν_integral,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    by_cases h : y<t
    · have hp := T_pos s (show 0<t from ht)
      simp only [indicator,mem_Ioi,h,if_true,Median.first hs,cutW]
      field_simp
      ring
    simp [indicator,h]
  rw [(tailW_integrands hs hy).1,he,integral_sub (pdf_int hs).integrableOn
    (hi.integrableOn.const_mul _),integral_const_mul,(tail_pdf hs hy).1,tail_exp hy,RZ,RW]
  ring

theorem tailW_bias (hs : 0<1+2*s) (hy : 0<y) :
    (∫ z in {z | hW s y < W s z}, W s z ∂unit.prod (ν s)) = QW s y := by
  have hi : Integrable (fun x => Real.exp (-x)) pos := integrableOn_exp_neg_Ioi 0
  have he : (∫ t in Ioi y, (1-(cutW s y t)^2)*Z s t ∂ν s) =
      ∫ t in Ioi y, pdf s t*Z s t - ((1+s)*(1+2*s)/2*(T s y)^2)*Real.exp (-t) ∂pos := by
    rw [← integral_indicator measurableSet_Ioi,ν_integral,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    by_cases h : y<t
    · have hp := T_pos s (show 0<t from ht)
      simp only [indicator,mem_Ioi,h,if_true,Median.first hs,cutW,Z]
      field_simp
      ring
    simp [indicator,h]
  rw [(tailW_integrands hs hy).2,he,integral_sub (ν_integrable.mp (Z_int hs)).integrableOn
    (hi.integrableOn.const_mul _),integral_const_mul,(tail_pdf hs hy).2,tail_exp hy,QW_eq]
  ring

end Planar.XY
