import LCIndicator
import LCCharge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {p : ℝ} {K : Set E}

def weight (s p m : ℝ) := m*FG.J 1 s 0/(2*p)

theorem weight_pos (hs : 0<1+2*s) (hp : 0<p) (hm : 0<m) : 0 < weight s p m :=
  div_pos (mul_pos hm (J1pos hs)) (by positivity)

theorem loss_pull (hs : 0<1+2*s) (hu : 0<u) (hγ : 0<γ)
    (hτ : τ = shift (lawFn s u γ) g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) (ht : 0<t) :
    loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p) t = fun x =>
    (T s t/p)^2/(2*γ*weight s p (M g)) *
      charged c (M g) (lawFn s u γ) g (t,γ • z+(T s t/p) • x) := by
  funext x
  let w := M g*Real.exp (-t)
  let y := γ • z+(T s t/p) • x
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have hy : p • y = (p*γ) • z+T s t • x := by
    rw [show y=γ • z+(T s t/p) • x from rfl,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ hp'.ne']
  have ha : layer (M g) (lawFn s u γ) (t,y) =
      w*(model u (p*γ) (T (-s) τ/γ) (T s t)).indicator (fun _ => (1:ℝ)) (p • y) := by
    simp only [layer,indicator,input_iff hs hu hγ hτ hg hp,w]
    split <;> simp
  rw [hy] at ha
  have hb : layer (M g) g (t,y) = w*(shell K 0 p).indicator (fun _ => (1:ℝ)) x := by
    simp only [layer,y,indicator,gauge_iff hg hK h₀ hp' hG ht,w]
    split <;> simp
  have hm := hg.M_eq.1
  have hw : 0<w := mul_pos hm (Real.exp_pos _)
  have hh (r : ℝ) : charge c (w*r) = w*charge c r := by
    rw [charge,abs_mul,abs_of_pos hw,charge]
    ring
  change _ = _ * charged _ _ _ _ (t,y)
  rw [charged,ha,hb,← mul_sub,hh,← mul_assoc]
  unfold loss
  congr 1
  have hj := J1pos hs
  unfold pdf weight w
  field_simp
  ring

theorem loss_integral (hs : 0<1+2*s) (hu : 0<u) (hγ : 0<γ)
    (hτ : τ = shift (lawFn s u γ) g) (hg : Law s g) (hp : p=Real.exp (-s*τ))
    (hK : Solid K) (h₀ : 0∈K) (hG : g=TD.gauge s (M g) K (γ • z)) (ht : 0<t) :
    (∫ x, loss s c u (p*γ) (T (-s) τ/γ) z (shell K 0 p) t x) =
      (2*γ*weight s p (M g))⁻¹*(∫ x, charged c (M g) (lawFn s u γ) g (t,x)) := by
  let G := fun x => charged c (M g) (lawFn s u γ) g (t,x)
  have hp' : 0<p := hp.symm ▸ Real.exp_pos _
  have htp := div_pos (T_pos s ht) hp'
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => G (γ • z + x)) (T s t/p) (hR:=htp.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ E=2 by
    simp [E,Space]] at h
  rw [loss_pull hs hu hγ hτ hg hp hK h₀ hG ht,integral_const_mul,h]
  change _ * (_ * ∫ x, G x) = _ * ∫ x, G x
  rw [← mul_assoc,div_eq_mul_inv,mul_right_comm ((T s t/p)^2),
    mul_inv_cancel₀ (pow_pos htp 2).ne',one_mul]

end Planar.LB
