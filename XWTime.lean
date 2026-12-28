import XWExp
import XYResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


theorem decay_bound (ha : 1/2<a) (hs : s=(a-1)/2)
    (ht : T s x=2/(2*a-1)) (hx : 0≤x) :
    Real.exp (-((1+s)*x)) ≤ (3*a-1)^2/(17*a^2+2*a+1) := by
  have hp : 0<a := by linarith
  have hd : 0<2*a-1 := by linarith
  have h₃ : 0<3*a-1 := by linarith
  have h₄ : 0<17*a^2+2*a+1 := by positivity
  have h := trap hx s
  rw [←decay,ht,hs] at h
  field_simp at h
  rw [div_le_div_iff_of_pos_right hd] at h
  have hv : 2*(a+1)/(3*a-1) ≤ (1+s)*x := by
    rw [div_le_iff₀ h₃,hs]
    nlinarith only [mul_le_mul_of_nonneg_left (show 4≤x*(3*a-1) by linarith only [h])
      (show 0≤a+1 by positivity)]
  rw [Real.exp_neg,←one_div,div_le_div_iff₀ (Real.exp_pos _) h₄]
  have hw := (quad_exp (show 0≤2*(a+1)/(3*a-1) by positivity)).trans (Real.exp_le_exp.mpr hv)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  exact le_of_eq (by field_simp;ring)

theorem times (ha : 1/2<a) (hs : s=(a-1)/2) (hy : T s y=2/a) :
    ∃ t>0, T s t=2/(a-1/2) ∧ 0≤t-y ∧ T s (t-y)=2/(2*a-1) := by
  have hp : 0<a := by linarith
  have hd : 0<2*a-1 := by linarith
  have hu : 0<a-1/2 := by linarith
  let t := time s (2/(a-1/2))
  have ht : T s t=2/(a-1/2) :=
    T_time ⟨by positivity,by rw [hs,←mul_div_assoc,div_lt_iff₀ hu];linarith⟩
  have ht' : 0<t := (T_strict s).lt_iff_lt.mp (by rw [T_zero,ht];positivity)
  have ht₀ : y<t := (T_strict s).lt_iff_lt.mp (by
    rw [ht,hy,div_lt_div_iff₀ hp hu];linarith)
  refine ⟨t,ht',ht,(sub_pos.mpr ht₀).le,?_⟩
  have h := T_add s y (t-y)
  rw [add_sub_cancel,ht,←decay,hy] at h
  have he : 1-s*(2/a)=1/a := by rw [hs];field_simp
  rw [he] at h
  field_simp at h ⊢
  rw [mul_comm a 2,div_eq_iff hd.ne'] at h
  linarith only [h]

theorem intercept (ha : 1/2<a) (hs : s=(a-1)/2) (hy : T s y=2/a)
    (ht : T s t=2/(a-1/2)) (hd : T s (t-y)=2/(2*a-1)) :
    fZ s t-QZ s t/a =
      (a+1/2)/(a+1)*Real.exp (-((1+s)*(t-y)))*fZ s y := by
  have hp : 0<a := by linarith
  have hu : 0<a-1/2 := by linarith
  have hv : 0<2*a-1 := by linarith
  have hw : 0<a+1 := by positivity
  have he : Real.exp (-((1+s)*(t-y))) =
      Real.exp (-t)/Real.exp (-y)*(1-s*(2/(2*a-1))) := by
    rw [show -((1+s)*(t-y))=(-t- -y)+ -s*(t-y) by ring, Real.exp_add, Real.exp_sub,←decay,hd]
  have hc : 0<a*2-1 := by linarith
  have hk : 2/(a-1/2)=4/(2*a-1) := by
    rw [div_eq_div_iff hu.ne' hv.ne'];ring
  rw [he,fZ,QZ,fZ,ht,hk,hy,hs]
  field_simp [hc.ne',hv.ne']
  ring

end Planar.XW
