import NKAmount
import NKCost
import NKLaw
import LDProb

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def price (s m : ℝ) := ∫ t, pdf s t * |1-T s t/m| ∂LB.pos

theorem price_nn (s m : ℝ) : 0 ≤ price s m := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact mul_nonneg (pdf_nn s ht) (abs_nonneg _)

theorem price_int (hs : 0<1+2*s) (m : ℝ) :
    Integrable (fun t => pdf s t * |1-T s t/m|) LB.pos := by
  letI := ν_prob hs
  exact ν_integrable.mp (((integrable_const (1:ℝ)).sub ((LB.T_int hs).div_const m)).abs)

def shiftLaw (s u C m : ℝ) := tilted s u ((1+u)*C) (angle m C)

def allowance (s u m C : ℝ) :=
  (1 / LB.mass s u ((1+u)*C)) *
  (4*V₀ u*C^2 + (FG.J 1 s 0 * price s m + V₀ u*C/m^2 * JGTV.mass 2 s m))

theorem estimate (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m) (hC : 0<C)
    (h₁ : C≤1/4) (h₂ : -s*C ≤ 1/2) :
    FP.dist s (shiftLaw s u C m) ≤ allowance s u m C * C := by
  let f := shiftLaw s u C m
  let a := angle m C
  let w := -vec ((1-a)*C)
  have hγ : 0≤(1+u)*C := by positivity
  have ang := angle_ok hu hm hC
  obtain ⟨hf,hM,hlev⟩ := normalizedA hs ang hγ
  change Law s f at hf
  have hp := hf.M_eq.1
  have hj := J1pos hs
  obtain ⟨hi,hd⟩ := balanced_cost hf (by decide) (adm hs) zero_lt_one hC.le
    (by linarith) (trial_solid ang) (trial_mem ang) w
  have hover : JGTV.overflow f s 1 C (trial u a) ≤ 4*M f*V₀ u*C^3 := by
    have hvol : volume.real (trial u a) ≤ V₀ u := by
      rw [trial_vol ang]
      exact mul_le_of_le_one_right (vol_pos hu).le (sub_le_self _ (sq_nonneg _))
    refine (JGTV.overflow_le hf zero_lt_one hC.le h₁ h₂ (trial u a)).trans ?_
    rw [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by positivity))
      (by positivity)
  have hi₁ := (price_int hs m).const_mul (M f*C*FG.J 1 s 0)
  have hi₂ := (JGTV.weight_int (adm hs) hm.le).integrable.const_mul (M f*V₀ u*C^2/m^2)
  have hbound : (∫ y in Ioi 0, balError f s 1 C (trial u a) w y) ≤
      ∫ y in Ioi 0, (M f*C*FG.J 1 s 0) * (pdf s y*|1-T s y/m|) +
        (M f*V₀ u*C^2/m^2) * JGTV.weight 2 s m y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    have hy' : level f y = box u ((1+u)*C) (T s y) (a*T s y) := hlev y hy
    rw [balError,one_mul,hy']
    refine (mul_le_mul_of_nonneg_right (shell_bound hu hm hC (T_pos s hy))
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hd.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold allowance price LB.pos JW.pos
  ring

end Planar.NK
