import OKShell
import OKCost
import LCResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def Balance (s u a b d : ℝ) := 1-lin u a a = lin u b d * (FG.J 2 s 0/FG.J 1 s 0)

def price (s u a b d : ℝ) := ∫ y, cost u a b d (T s y) ∂ν s

theorem balance_int (hs : 0<1+2*s) (h : Balance s u a b d) (γ m : ℝ) :
    IntegrableOn (fun y => q u γ a b d (T s y)*(m*Real.exp (-y))) (Ioi 0) ∧
      (∫ y in Ioi 0, q u γ a b d (T s y)*(m*Real.exp (-y))) = 0 := by
  letI := ν_prob hs
  let g := fun y => (1-lin u a a) - lin u b d * T s y
  have hi : Integrable g (ν s) :=
    (integrable_const _).sub ((T_int hs).const_mul _)
  have hz : (∫ y, g y ∂ν s) = 0 := by
    unfold g
    rw [integral_sub (integrable_const _) ((T_int hs).const_mul _),integral_const_mul,
      integral_const,ν_integral (T s),pdf_T_mass]
    unfold Balance at h
    simp [Measure.real,h]
  rw [ν_integral] at hz
  have hj := J1_pos hs
  have he : (fun y => q u γ a b d (T s y)*(m*Real.exp (-y))) =
      (fun y => (γ*m*FG.J 1 s 0) * (pdf s y * g y)) := by
    ext y
    unfold q pdf g lin
    field_simp
    ring
  rw [he]
  refine ⟨(ν_integrable.mp hi).const_mul _,?_⟩
  unfold LB.pos JW.pos at hz
  rw [integral_const_mul,hz,mul_zero]

theorem cost_int (hs : 0<1+2*s) (u a b d : ℝ) :
    Integrable (fun y => pdf s y * cost u a b d (T s y)) LB.pos := by
  letI := ν_prob hs
  have h (b : ℝ) : Integrable (fun y => a+b*T s y) (ν s) :=
    (integrable_const _).add ((T_int hs).const_mul _)
  exact ν_integrable.mp ((h b).abs.const_mul u |>.add ((integrable_const 1).sub (h d)).abs)

end Planar.OK
