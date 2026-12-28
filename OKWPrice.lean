import OKWL

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}

variable {F L : ℝ → ℝ} {p : ℝ}

theorem wall_price (hs : 0<1+2*s) (hu : 0<u) (ha : a∈Icc (0:ℝ) 1)
    (heq : (1-a)*(1-p) = u⁻¹*a*(1-m))
    (hp : p∈Icc (0:ℝ) 1) (hm : m∈Icc (0:ℝ) 1)
    (ep : (∫ t, |1-p*Z s t| ∂ν s) = F c + c*(1-p))
    (em : (∫ t, |1-m*W s t| ∂LB.unit.prod (ν s)) = L (-c) + (-c)*(1-m)) :
    ∃ b d e, 0≤b ∧ 0≤d ∧ 0≤e ∧ Balance₂ s u b d e ∧
      price₂ s u b d e = (1-a)*F c + a*(u⁻¹*L (-c)) := by
  letI := ν_prob hs
  let r := (1+2*s)/2
  let b := u⁻¹*a
  have hbr : u*b=a := by rw [show b = u⁻¹*a from rfl,mul_inv_cancel_left₀ hu.ne']
  have hr : 0<r := by unfold r;positivity
  have hp' := hp.1
  have hm' := hm.1
  have ha' := ha.1
  have ha'' := sub_nonneg.mpr ha.2
  have hb : 0≤b := by unfold b;positivity
  refine ⟨b,(1-a)*p*r,2*b*m*r,hb,by positivity,by positivity,?_,?_⟩
  · have h := Z_mass hs
    unfold Z at h
    rw [integral_const_mul,ν_integral,pdf_T_mass] at h
    unfold Balance₂
    rw [show (1-a)*p*r-2*b*m*r/2 = ((1-a)*p-b*m)*r by ring,mul_assoc]
    change r*(FG.J 2 s 0 / FG.J 1 s 0) = 1 at h
    rw [h]
    change (1-a)*(1-p) = b*(1-m) at heq
    linarith only [heq,hbr]
  have hwall : (∫ t, wall b (2*b*m*r) (T s t) ∂ν s) = b*(L (-c)+ -c*(1-m)) := by
    have hh : Integrable (fun z => b * |1-m*W s z|) (LB.unit.prod (ν s)) :=
      (((integrable_const (1:ℝ)).sub ((W_int hs).const_mul m)).abs.const_mul b)
    rw [← em,← integral_const_mul,integral_prod_symm _ hh]
    unfold wall
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards with x
    rw [show 2*b*m*r*(T s t*x)-b = -(b*(1-m*W s (x,t))) by unfold W Z r;ring,
      abs_neg,abs_mul,abs_of_nonneg hb]
  have hcost (t : ℝ) : cost₂ u b ((1-a)*p*r) (2*b*m*r) (T s t) =
      (1-a)*|1-p*Z s t| + wall b (2*b*m*r) (T s t) := by
    rw [cost₂,hbr,show 1-a-(1-a)*p*r*T s t = (1-a)*(1-p*Z s t) by unfold Z r;ring,
      abs_mul,abs_of_nonneg ha'']
  have hi : Integrable (fun t => |1-p*Z s t|) (ν s) :=
    ((integrable_const _).sub ((Z_int hs).const_mul p)).abs
  have hw : Integrable (fun t => wall b (2*b*m*r) (T s t)) (ν s) :=
    (prod_int hs b (2*b*m*r)).integral_prod_right
  unfold price₂
  simp_rw [hcost]
  rw [integral_add (hi.const_mul _) hw,integral_const_mul,ep,hwall]
  unfold b
  linarith only [congrArg (· * c) heq]

end Planar.OK
