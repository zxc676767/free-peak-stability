import OKWQ

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}
def allowance₂ (s u b d e γ : ℝ) :=
  (1 / LB.mass s u γ) *
  (4*(V₀ u + γ*d)*γ^2*b^3 +
    (FG.J 1 s 0/2 * price₂ s u b d e + γ*C₂ u b d e * JGTV.mass 2 s 1))

theorem estimate₂ (hs : 0<1+2*s) (hu : 0<u) (hγ : γ∈Icc (0:ℝ) 1)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1)
    (h₁ : γ*b≤1/4) (h₂ : -s*(γ*b) ≤ 1/2) (h₃ : Balance₂ s u b d e) :
    FP.dist s (lawFn s u γ) ≤ allowance₂ s u b d e γ * γ := by
  let f := lawFn s u γ
  let W := blade u γ e d
  have hg := hγ.1
  obtain ⟨hf,hM,hlev⟩ := normalized hs hu hg
  change Law s f at hf
  have hp := hf.M_eq.1
  have hj := J1_pos hs
  obtain ⟨hW,h₀⟩ := blade_solid hu hg he hd h
  obtain ⟨hq,hq'⟩ := balance_int₂ hs h₃ γ (M f)
  obtain ⟨hi,hdist⟩ := balanced_cost hf (by decide) (adm hs) zero_lt_one (mul_nonneg hg hb)
    (by linarith only [h₂]) hW h₀ (-NK.vec (γ*b)) hq hq'
  have hover := JGTV.overflow_le hf zero_lt_one (mul_nonneg hg hb) h₁ h₂ (blade u γ e d)
  have hvol : volume.real (blade u γ e d) ≤ V₀ u + γ*d := by
    have hl : blade u γ e d ⊆ LB.slice u (γ*d) 1 := inter_subset_left
    simpa only [slice_volume hu (mul_nonneg hg hd) zero_le_one,one_pow,mul_one] using
      measureReal_mono (μ:=volume) hl (LB.compact ..).measure_lt_top.ne
  have hover := hover.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvol (by positivity : 0≤4*(M f*1^2))) (by positivity))
  have hi₁ := (cost_int₂ hs u b d e).const_mul (M f*γ*FG.J 1 s 0/2)
  have hi₂ := (JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul (M f*γ^2*C₂ u b d e)
  have hbound : (∫ y in Ioi 0, balError (fun y => q₂ u γ b d e (T s y)) f s 1 (γ*b) W (-NK.vec (γ*b)) y) ≤
      ∫ y in Ioi 0, (M f*γ*FG.J 1 s 0/2) * (pdf s y*cost₂ u b d e (T s y)) +
        (M f*γ^2*C₂ u b d e) * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    have hy' : level f y = LB.slice u γ (T s y) := hlev y hy
    rw [balError,one_mul,hy']
    refine (mul_le_mul_of_nonneg_right (blade_bound hγ (T_pos s hy) hu hb hd he h)
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hdist.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold allowance₂ price₂
  rw [ν_integral]
  unfold LB.pos JW.pos
  ring


end Planar.OK
