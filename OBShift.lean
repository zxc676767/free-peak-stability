import OBPoint
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}

namespace Median
theorem first (hs : 0<1+2*s) (x : ℝ) :
    pdf s x = Real.exp (-x)*T s x*(1+s) := by
  have h := ref_mass (n:=1) (s:=s) (by norm_num; linarith)
  norm_num [normC,Finset.Icc_self] at h
  rw [pdf]
  apply (div_eq_iff (J1_pos hs).ne').mpr
  rw [mul_assoc,show (1+s)*FG.J 1 s 0 = 1 from h,mul_one]

theorem shifted (hs : 0<1+2*s) (hz : Z s t=1) (he : Real.exp (-s*t)=1/(1+2*s))
    (x : ℝ) : pdf s (t+x)*Z s (t+x) = Real.exp (-t)/(1+2*s)^2 *
    (2*(1+2*s)*(1+s)*Real.exp (-x) + 2*(1+2*s)*pdf s x + pdf s x * Z s x) := by
  have ht : T s t = 2/(1+2*s) := (eq_div_iff hs.ne').mpr (by unfold Z at hz; linarith)
  simp only [first hs,Z,neg_add,Real.exp_add,T_add s t x,ht,he]
  field_simp
  ring

theorem value (hs : 0<1+2*s) (hz : Z s t=1) (he : Real.exp (-s*t)=1/(1+2*s)) :
    (∫ x, pdf s (t+x)*Z s (t+x) ∂pos) = Real.exp (-t)*P (1+2*s)/(1+2*s)^2 := by
  have hi : Integrable (fun x => Real.exp (-x)) pos := integrableOn_exp_neg_Ioi 0
  have hx : (∫ x, Real.exp (-x) ∂pos)=1 := by simpa [pos,JW.pos] using integral_exp_neg_Ioi 0
  have hv := Z_mass hs
  rw [ν_integral] at hv
  simp only [shifted hs hz he,integral_const_mul]
  have hsum : Integrable (fun x => 2*(1+2*s)*(1+s)*Real.exp (-x) + 2*(1+2*s)*pdf s x) pos :=
    (hi.const_mul _).add ((pdf_int hs).const_mul _)
  rw [integral_add hsum
    (ν_integrable.mp (Z_int hs)),integral_add (hi.const_mul (2*(1+2*s)*(1+s))) ((pdf_int hs).const_mul (2*(1+2*s))),
    integral_const_mul,integral_const_mul,hx,pdf_mass hs,hv]
  unfold P
  ring
end Median

end Planar.LB
