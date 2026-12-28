import OKPairShell


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}
variable {w : ℝ}
def PBal (s u a w b d e : ℝ) := 1-lin u a (a+u*w)-w = (lin u b d-e) * (FG.J 2 s 0/FG.J 1 s 0)

def pprice (s u a w b d e : ℝ) := ∫ y, pcost u a w b d e (T s y) ∂ν s

theorem pbal_int (hs : 0<1+2*s) (h : PBal s u a w b d e) (γ m : ℝ) :
    IntegrableOn (fun y => pq u γ a w b d e (T s y)*(m*Real.exp (-y))) (Ioi 0) ∧
      (∫ y in Ioi 0, pq u γ a w b d e (T s y)*(m*Real.exp (-y))) = 0 := by
  letI := ν_prob hs
  let g := fun y => (1-lin u a (a+u*w)-w) - (lin u b d-e) * T s y
  have hi : Integrable g (ν s) :=
    (integrable_const _).sub ((T_int hs).const_mul _)
  have hz : (∫ y, g y ∂ν s) = 0 := by
    unfold g
    rw [integral_sub (integrable_const _) ((T_int hs).const_mul _),integral_const_mul,
      integral_const,ν_integral (T s),pdf_T_mass]
    unfold PBal at h
    simp [Measure.real,h]
  rw [ν_integral] at hz
  have hj := J1_pos hs
  have he : (fun y => pq u γ a w b d e (T s y)*(m*Real.exp (-y))) =
      (fun y => (γ*m*FG.J 1 s 0) * (pdf s y * g y)) := by
    ext y
    unfold pq pdf g lin
    field_simp
    ring
  rw [he]
  refine ⟨(ν_integrable.mp hi).const_mul _,?_⟩
  unfold LB.pos JW.pos at hz
  rw [integral_const_mul,hz,mul_zero]

theorem pcost_int (hs : 0<1+2*s) (u a w b d e : ℝ) :
    Integrable (fun y => pdf s y * pcost u a w b d e (T s y)) LB.pos := by
  letI := ν_prob hs
  have h (b : ℝ) : Integrable (fun y => a+b*T s y) (ν s) :=
    (integrable_const _).add ((T_int hs).const_mul _)
  have hd : Integrable (fun y => a+u*w+d*T s y) (ν s) := (integrable_const _).add ((T_int hs).const_mul _)
  have he : Integrable (fun y => -w+e*T s y) (ν s) := (integrable_const _).add ((T_int hs).const_mul _)
  exact ν_integrable.mp ((((h b).abs.const_mul u).add ((integrable_const 1).sub hd).abs).add he.abs)


def pbot (s u a w d e : ℝ) :=
  ((1-lin u a (a+u*w)-w)/(FG.J 2 s 0/FG.J 1 s 0)+e-d)/u

theorem pbot_iff (hs : 0<1+2*s) (hu : 0<u) :
    pbot s u a w d e=b ↔ PBal s u a w b d e := by
  rw [pbot,div_eq_iff hu.ne',sub_eq_iff_eq_add,← eq_sub_iff_add_eq,
    div_eq_iff (div_pos (J2_pos hs) (J1_pos hs)).ne']
  simp only [PBal,lin,mul_comm b u]

theorem pcost_cont (hs : 0<1+2*s) :
    pprice s u a w b d e = u*affine (ν s) (T s) a b +
      affine (ν s) (T s) (1-(a+u*w)) (-d) + affine (ν s) (T s) (-w) e := by
  letI := ν_prob hs
  have hi (a b : ℝ) : Integrable (fun y => |a+b*T s y|) (ν s) :=
    ((integrable_const _).add ((T_int hs).const_mul _)).abs
  unfold pprice pcost affine
  simp_rw [show ∀ t : ℝ, 1-(a+u*w+d*t)=1-(a+u*w)+ -d*t by intro t;ring]
  have h₀ : Integrable (fun t => u*|a+b*T s t| + |1-(a+u*w)+ -d*T s t|) (ν s) :=
    ((hi a b).const_mul u).add (hi _ _)
  rw [integral_add h₀ (hi (-w) e),
    integral_add ((hi a b).const_mul u) (hi _ _),integral_const_mul]

theorem blend_price (hs : 0<1+2*s) (hu : 0<u) (hm : m∈Icc (0:ℝ) 1)
    (a A b B d D : ℝ) :
    pprice s u ((1-m)*a) (m*A/u) ((1-m)*b) ((1-m)*d+m*D) (-(m*B)/u) ≤
    (1-m)*price s u a b d + m*price s u⁻¹ A B D := by
  letI := ν_prob hs
  have hi (u a b d : ℝ) : Integrable (fun y => cost u a b d (T s y)) (ν s) :=
    ν_integrable.mpr (cost_int hs u a b d)
  unfold pprice price
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi u a b d).const_mul _) ((hi u⁻¹ A B D).const_mul _)]
  apply integral_mono (ν_integrable.mpr (pcost_int hs ..))
    (((hi ..).const_mul _).add ((hi ..).const_mul _))
  intro y
  let t := T s y
  change pcost u _ _ _ _ _ t ≤ (1-m)*cost u a b d t + m*cost u⁻¹ A B D t
  unfold pcost cost
  rw [show (1-m)*a+(1-m)*b*t=(1-m)*(a+b*t) by ring,
    show 1-((1-m)*a+u*(m*A/u)+((1-m)*d+m*D)*t)=(1-m)*(1-(a+d*t))+m*(1-(A+D*t)) by field_simp;ring,
    show -(m*A/u)+ -(m*B)/u*t= -((m/u)*(A+B*t)) by ring,abs_neg]
  refine le_trans (add_le_add (add_le_add le_rfl (abs_add_le _ _)) le_rfl) ?_
  simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2),abs_of_nonneg hm.1,
    abs_of_nonneg (div_nonneg hm.1 hu.le)]
  exact le_of_eq (by ring)

theorem blend_bal (hu : 0<u) (h : Balance s u a b d) (h' : Balance s u⁻¹ A B D) (m : ℝ) :
    PBal s u ((1-m)*a) (m*A/u) ((1-m)*b) ((1-m)*d+m*D) (-(m*B)/u) := by
  unfold PBal lin
  unfold Balance lin at h h'
  rw [mul_div_cancel₀ _ hu.ne']
  simp only [div_eq_mul_inv] at h h' ⊢
  linear_combination (1-m)*h+m*h'

end Planar.OK
