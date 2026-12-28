import OKEnclose
import OKJoint

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {w : ℝ}

def bound (s w b : ℝ) :=
   (32*b^2+(2*w+4*b)*JGTV.mass 2 s 1)*(1+(1+2*s)*b)/FG.J 2 s 0

theorem edge_estimate (hs : 0<1+2*s) (hu : 0<u) (hb : 0<b)
    (h₁ : 2*b ≤ 1/4) (h₂ : |s| *(2*b) ≤ 1/2) :
    direct s u ((1+u)*b) ≤ bound s (edge u) b := by
  let γ := (1+u)*b
  let C := (1+edge u)*b
  let f := lawFn s u γ
  let W := LB.slice u 0 1
  have hg : 0<γ := by unfold γ;positivity
  have hw := edge_pos hu
  have hc : 0<C := by unfold C;positivity
  have hc' : C≤2*b := mul_le_mul_of_nonneg_right
    (show 1+edge u≤2 by linarith only [edge_le hu]) hb.le
  have hc'' : -s*C ≤ 1/2 := (mul_le_mul (neg_le_abs s) hc' hc.le (abs_nonneg _)).trans h₂
  have hv := vol_pos hu
  have hW : Solid W := body_solid hu one_pos
  obtain ⟨z,hz⟩ := enclose hu hb
  obtain ⟨hf,hM,hlev⟩ := normalized hs hu hg.le
  change Law s f at hf
  have hp := hf.M_eq.1
  obtain ⟨hi,hd⟩ := JGTV.affine_cost hf (by decide) (adm hs) zero_lt_one hc.le
    (by linarith only [hc'']) hW (LB.zero_mem u le_rfl zero_le_one) z
  have hover : JGTV.overflow f s 1 C W ≤ 4*M f *V₀ u*(2*b)^3 := by
    refine (JGTV.overflow_le hf one_pos hc.le (hc'.trans h₁) hc'' W).trans ?_
    rw [one_pow,mul_one,show volume.real W=V₀ u by unfold W;rw [body_vol hu one_pos];ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hc' 3) (by positivity)
  let A := M f*V₀ u*b*(2*edge u + 4*b)
  have hbound : (∫ y in Ioi 0, JGTV.levelError f s 1 C W z y) ≤
      ∫ y in Ioi 0, A * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi ((JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul A)
      measurableSet_Ioi
    intro y hy
    have hy' : level f y = LB.slice u γ (T s y) := hlev y hy
    rw [JGTV.levelError,one_mul,hy']
    refine (mul_le_mul_of_nonneg_right (box_delta hu hb (T_pos s hy)
      (hz _ (T_pos s hy))) (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    unfold A JGTV.weight BP.high;ring
  rw [integral_const_mul,JGTV.weight_mass] at hbound
  have hm : M f * V₀ u ≤ 1/FG.J 2 s 0 := by
    change M f = _ at hM
    rw [hM,one_div,inv_mul_eq_div,div_le_div_iff₀ (mass_pos hs hu hg.le) (J2_pos hs)]
    unfold LB.mass
    linarith only [mul_pos hg (J1_pos hs)]
  have hm' : 0 ≤ JGTV.mass 2 s 1 := by
    rw [← JGTV.weight_mass]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hq : γ/V₀ u = 2*b := by unfold γ V₀;field_simp;ring
  change direct s u γ ≤ _
  rw [direct,gap,LB.exact_gap hs hu hg.le,hq,Real.sqrt_sq (by positivity),div_le_iff₀ (by positivity)]
  refine hd.trans ((add_le_add hover hbound).trans ?_)
  unfold A
  have hx := mul_le_mul_of_nonneg_right hm
    (show 0≤32*b^3+b*(2*edge u+4*b)*JGTV.mass 2 s 1 by positivity)
  refine le_trans (b:=M f * V₀ u * (32*b^3+b*(2*edge u+4*b)*JGTV.mass 2 s 1))
    (by exact le_of_eq (by ring)) (hx.trans_eq ?_)
  have hj := J2_pos hs
  unfold bound
  field_simp
  ring

end Planar.OK
