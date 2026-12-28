import OKQ

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def allowance (s u a b d γ : ℝ) :=
  (1 / LB.mass s u γ) *
  (4*(V₀ u + γ*lin u b d + γ^2*rem u b d)*γ^2*a^3 +
    (FG.J 1 s 0/2 * price s u a b d + γ*C₀ u b d * JGTV.mass 2 s 1))

theorem estimate (hs : 0<1+2*s) (hu : 0<u) (hγ : γ∈Icc (0:ℝ) 1)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤d) (h : 0<1+γ*b)
    (h₁ : γ*a≤1/4) (h₂ : -s*(γ*a) ≤ 1/2) (h₃ : Balance s u a b d) :
    FP.dist s (lawFn s u γ) ≤ allowance s u a b d γ * γ := by
  let f := lawFn s u γ
  let W := tr u 1 γ b d
  have hg := hγ.1
  have ha' := ha.1
  obtain ⟨hf,hM,hlev⟩ := normalized hs hu hg
  change Law s f at hf
  have hp := hf.M_eq.1
  have hj := J1_pos hs
  obtain ⟨hW,h₀⟩ := tr_solid hu hg h hb
  obtain ⟨hq,hq'⟩ := balance_int hs h₃ γ (M f)
  obtain ⟨hi,hd⟩ := balanced_cost hf (by decide) (adm hs) zero_lt_one (mul_nonneg hg ha')
    (by linarith only [h₂]) hW h₀ 0 hq hq'
  have hover := JGTV.overflow_le hf zero_lt_one (mul_nonneg hg ha') h₁ h₂ (tr u 1 γ b d)
  rw [tr_vol hu hg h.le hb] at hover
  have hi₁ := (cost_int hs u a b d).const_mul (M f*γ*FG.J 1 s 0/2)
  have hi₂ := (JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul (M f*γ^2*C₀ u b d)
  have hbound : (∫ y in Ioi 0, balError (fun y => q u γ a b d (T s y)) f s 1 (γ*a) W 0 y) ≤
      ∫ y in Ioi 0, (M f*γ*FG.J 1 s 0/2) * (pdf s y*cost u a b d (T s y)) +
        (M f*γ^2*C₀ u b d) * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    have hy' : level f y = LB.slice u γ (T s y) := hlev y hy
    rw [balError,one_mul,hy']
    refine (mul_le_mul_of_nonneg_right (shell_bound hu hγ (T_pos s hy) ha hb h)
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hd.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold allowance price
  rw [ν_integral]
  unfold LB.pos JW.pos
  ring

end Planar.OK
