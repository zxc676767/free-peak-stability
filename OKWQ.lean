import OKWall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}
def Balance₂ (s u b d e : ℝ) := 1-(u+1)*b = (d-e/2) * (FG.J 2 s 0/FG.J 1 s 0)

def price₂ (s u b d e : ℝ) := ∫ y, cost₂ u b d e (T s y) ∂ν s

theorem balance_int₂ (hs : 0<1+2*s) (h : Balance₂ s u b d e) (γ m : ℝ) :
    IntegrableOn (fun y => q₂ u γ b d e (T s y)*(m*Real.exp (-y))) (Ioi 0) ∧
      (∫ y in Ioi 0, q₂ u γ b d e (T s y)*(m*Real.exp (-y))) = 0 := by
  letI := ν_prob hs
  let g := fun y => (1-(u+1)*b) - (d-e/2) * T s y
  have hi : Integrable g (ν s) :=
    (integrable_const _).sub ((T_int hs).const_mul _)
  have hz : (∫ y, g y ∂ν s) = 0 := by
    unfold g
    rw [integral_sub (integrable_const _) ((T_int hs).const_mul _),integral_const_mul,
      integral_const,ν_integral (T s),pdf_T_mass]
    unfold Balance₂ at h
    simp [Measure.real,h]
  rw [ν_integral] at hz
  have hj := J1_pos hs
  have he : (fun y => q₂ u γ b d e (T s y)*(m*Real.exp (-y))) =
      (fun y => (γ*m*FG.J 1 s 0) * (pdf s y * g y)) := by
    ext y
    unfold q₂ pdf g
    field_simp
    ring
  rw [he]
  refine ⟨(ν_integrable.mp hi).const_mul _,?_⟩
  unfold LB.pos JW.pos at hz
  rw [integral_const_mul,hz,mul_zero]


theorem prod_int (hs : 0<1+2*s) (b e : ℝ) :
    Integrable (fun z => |e*(T s z.2*z.1)-b|) (LB.unit.prod (ν s)) := by
  letI := ν_prob hs
  have hr : Integrable (fun r : ℝ => r) LB.unit :=
    ((continuous_id' : Continuous fun r : ℝ => r).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [mul_comm (T s _) _]
  exact (((hr.mul_prod (T_int hs)).const_mul e).sub (integrable_const b)).abs

theorem cost_int₂ (hs : 0<1+2*s) (u b d e : ℝ) :
    Integrable (fun y => pdf s y * cost₂ u b d e (T s y)) LB.pos := by
  letI := ν_prob hs
  exact ν_integrable.mp ((((integrable_const (1-u*b)).sub
    ((T_int hs).const_mul d)).abs).add (prod_int hs b e).integral_prod_right)

end Planar.OK
