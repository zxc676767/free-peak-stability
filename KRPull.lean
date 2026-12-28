import KRIndicator
import KRHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

theorem loss_pull (hγ : 0<γ) (hg : Law 0 g) (hm : M g = cmpPeak γ η)
    (hF : PR.Solid F) (h₀ : 0∈F) (hG : g=TD.gauge 0 (M g) F (γ • z)) (ht : 0<t) :
    loss γ η z F t = fun x =>
       t^3/(2*γ*M g) * charged (M g) (lawFn 0 γ) g (t,γ • z + t • x) := by
  funext x
  let w := M g*Real.exp (-t)
  let y := γ • z + t • x
  have ha : layer (M g) (lawFn 0 γ) (t,y) =
      w*(model γ η t).indicator (fun _ => (1:ℝ)) y := by
    simp only [layer,indicator,input_iff hγ.le,← hm,w]
    split <;> simp
  have hb : layer (M g) g (t,y) = w*F.indicator (fun _ => (1:ℝ)) x := by
    simp only [layer,y,indicator,gauge_iff hg hF h₀ hG ht,w]
    split <;> simp
  have hp := hg.M_eq.1
  have hw : 0<w := mul_pos hp (Real.exp_pos _)
  have hh (r : ℝ) : charge (w*r) = w*charge r := by
    rw [charge,abs_mul,abs_of_pos hw,charge]
    ring
  change _ = _ * charged _ _ _ (t,y)
  rw [charged,ha,hb,← mul_sub,hh,← mul_assoc]
  unfold loss
  congr 1
  norm_num [pdf,Nat.factorial,w]
  field_simp
  ring

theorem loss_integral (hγ : 0<γ) (hg : Law 0 g) (hm : M g = cmpPeak γ η)
    (hF : PR.Solid F) (h₀ : 0∈F) (hG : g=TD.gauge 0 (M g) F (γ • z)) (ht : 0<t) :
    (∫ x, loss γ η z F t x) =
      (2*γ*M g)⁻¹*(∫ x, charged (M g) (lawFn 0 γ) g (t,x)) := by
  let G := fun x => charged (M g) (lawFn 0 γ) g (t,x)
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => G (γ • z + x)) t (hR:=ht.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ E=3 by
    simp [E,Space]] at h
  rw [loss_pull hγ hg hm hF h₀ hG ht,integral_const_mul,h]
  change _ * (_ * ∫ x, G x) = _ * ∫ x, G x
  rw [← mul_assoc,div_eq_mul_inv,mul_right_comm (t^3),mul_inv_cancel₀ (pow_pos ht 3).ne',one_mul]

end Planar.JW.Patch
