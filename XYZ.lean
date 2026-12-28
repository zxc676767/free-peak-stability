import XYBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

theorem shift (hy : 0<y) (f : ℝ→ℝ) :
    (∫ t in Ioi y, f t ∂ν s) = ∫ x, pdf s (y+x)*f (y+x) ∂pos := by
  rw [← integral_indicator measurableSet_Ioi,ν_integral]
  unfold pos JW.pos
  rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ y,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : 0<x
  · simp [indicator,h,hy.trans (lt_add_of_pos_right y h)]
  simp [indicator,h]

theorem tailZ_one (hs : 0<1+2*s) (hy : 0<y) :
    (∫ _ in Ioi y, (1:ℝ) ∂ν s) = RZ s y := by
  have hi : Integrable (fun x => Real.exp (-x)) pos := integrableOn_exp_neg_Ioi 0
  have hx : (∫ x, Real.exp (-x) ∂pos)=1 := by simpa [pos,JW.pos] using integral_exp_neg_Ioi 0
  have he (x : ℝ) : pdf s (y+x) =
      Real.exp (-y)*((1+s)*T s y*Real.exp (-x) + (1-s*T s y)*pdf s x) := by
    simp only [Median.first hs,T_add s y x,neg_add,Real.exp_add,← decay s y]
    ring
  rw [shift hy]
  simp_rw [mul_one,he]
  rw [integral_const_mul,integral_add (hi.const_mul _) ((pdf_int hs).const_mul _),
    integral_const_mul,integral_const_mul,hx,pdf_mass hs,RZ]
  ring

theorem tailZ_bias (hs : 0<1+2*s) (hy : 0<y) :
    (∫ t in Ioi y, Z s t ∂ν s) = QZ s y := by
  have hi : Integrable (fun x => Real.exp (-x)) pos := integrableOn_exp_neg_Ioi 0
  have hx : (∫ x, Real.exp (-x) ∂pos)=1 := by simpa [pos,JW.pos] using integral_exp_neg_Ioi 0
  have hz := Z_mass hs
  rw [ν_integral] at hz
  have he (x : ℝ) : pdf s (y+x)*Z s (y+x) = Real.exp (-y)*
      (((1+s)*(1+2*s)*(T s y)^2/2)*Real.exp (-x) +
       (1+2*s)*T s y*(1-s*T s y)*pdf s x +
       (1-s*T s y)^2*(pdf s x*Z s x)) := by
    simp only [Median.first hs,Z,T_add s y x,neg_add,Real.exp_add,← decay s y]
    ring
  have hu : Integrable (fun x => ((1+s)*(1+2*s)*(T s y)^2/2)*Real.exp (-x) +
      (1+2*s)*T s y*(1-s*T s y)*pdf s x) pos :=
    (hi.const_mul _).add ((pdf_int hs).const_mul _)
  rw [shift hy]
  simp_rw [he]
  rw [integral_const_mul,integral_add hu ((ν_integrable.mp (Z_int hs)).const_mul _),
    integral_add (hi.const_mul _) ((pdf_int hs).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hx,pdf_mass hs,hz,QZ]
  ring

theorem upper_z (hs : 0<1+2*s) (y : ℝ) : {t | hZ s y < Z s t} = Ioi y := by
  ext t
  rw [mem_setOf_eq,mem_Ioi,hZ,Z,Z,mul_lt_mul_iff_of_pos_left (by positivity), (T_strict s).lt_iff_lt]

theorem cutoff_eq (hs : 0<1+2*s) (hy : 0<y) (he : Z s y=1) :
    OK.cutoff (ν s) (Z s) = 1-QZ s y := by
  have hh := integral_add_compl (measurableSet_Ioi (a:=y)) (Z_int hs)
  rw [tailZ_bias hs hy,Z_mass hs] at hh
  have h : {x | Z s x < 1} =ᵐ[ν s] (Ioi y)ᶜ := by
    filter_upwards [Z_atomless hs 1] with x hx
    have hu := (Set.ext_iff.mp (upper_z hs y)) x
    change (Z s y < Z s x ↔ x∈Ioi y) at hu
    rw [he] at hu
    exact propext (show Z s x < 1 ↔ x∉Ioi y from by rw [← hu,not_lt];exact ⟨LT.lt.le,fun h => lt_of_le_of_ne h hx⟩)
  rw [OK.cutoff,setIntegral_congr_set h]
  linarith only [hh]

end Planar.XY
