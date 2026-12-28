import OKPairPrice


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}
variable {w : ℝ}
def pallow (s u a w b d e γ : ℝ) :=
  (1 / LB.mass s u γ) *
  (4*(V₀ u + γ*(lin u b d-e) + γ^2*(rem u b d-rem u e d))*γ^2*(a+w)^3 +
    (FG.J 1 s 0/2 * pprice s u a w b d e + γ*PC u b d e * JGTV.mass 2 s 1))

theorem pestimate (hpl : Placed s u γ v f) (hx₀ : γ*e≤v 0) (hx : v 0≤1/2)
    (hs : 0<1+2*s) (hu : 1≤u) (hγ : γ∈Icc (0:ℝ) 1)
    (ha : 0≤a) (hw : 0≤w) (hz : a+u*w≤1)
    (hb : b≤0) (hy' : 0≤d) (he : 0≤e) (hl : 0<1+γ*(b-e)) (hr₀ : 0≤a+b*γ*(a+w))
    (hh : 1/2<1+γ*b)
    (h₁ : γ*(a+w)≤1/4) (h₂ : -s*(γ*(a+w)) ≤ 1/2) (h₃ : PBal s u a w b d e) :
    FP.dist s f ≤ pallow s u a w b d e γ * γ := by
  let W := segment u 1 γ b d e
  have hu' := zero_lt_one.trans_le hu
  have hg := hγ.1
  have ha' := add_nonneg ha hw
  have hf := hpl.law
  have hM := hpl.peak hs hu' hg
  have hp := hf.M_eq.1
  have hj := J1_pos hs
  have hW := seg_solid hu' hg hb hy' he hl
  obtain ⟨hq,hq'⟩ := pbal_int hs h₃ γ (M f)
  have hv : v ∈ W := by
    unfold W
    obtain ⟨⟨h₀,_⟩,h₁,h₁'⟩ := hpl.vertex
    exact ⟨⟨hx₀,hx.trans hh.le⟩,h₁,by linarith only [h₁',mul_nonneg hg hy']⟩
  obtain ⟨hi,hd⟩ := hpl.cost hs (mul_nonneg hg ha')
    (by linarith only [h₂]) hW hv (-NK.vec (γ*w)) hq hq'
  have hover := JGTV.overflow_le hf zero_lt_one (mul_nonneg hg ha') h₁ h₂ (segment u 1 γ b d e)
  rw [seg_vol hu' hg hl.le (by linarith only [hb,hy',mul_nonneg hu'.le he] : b≤d+u*e)] at hover
  have hi₁ := (pcost_int hs u a w b d e).const_mul (M f*γ*FG.J 1 s 0/2)
  have hi₂ := (JGTV.weight_int (adm hs) zero_le_one).integrable.const_mul (M f*γ^2*PC u b d e)
  have hbound : (∫ y in Ioi 0, bal (pq u γ a w b d e (T s y)) (LB.slice u γ (T s y)) (shell W (-NK.vec (γ*w)) (T s y+γ*(a+w)))*(M f*Real.exp (-y))) ≤
      ∫ y in Ioi 0, (M f*γ*FG.J 1 s 0/2) * (pdf s y*pcost u a w b d e (T s y)) +
        (M f*γ^2*PC u b d e) * JGTV.weight 2 s 1 y := by
    apply setIntegral_mono_on hi (hi₁.add hi₂) measurableSet_Ioi
    intro y hy
    refine (mul_le_mul_of_nonneg_right (seg_bound hu hγ (T_pos s hy) ha hw hz hb hy' he hl hr₀)
      (mul_pos hp (Real.exp_pos _)).le).trans_eq ?_
    simp only [JGTV.weight,BP.high,pdf]
    field_simp
    ring
  unfold LB.pos JW.pos at hi₁
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,JGTV.weight_mass] at hbound
  refine hd.trans ((add_le_add hover hbound).trans_eq ?_)
  change M f = _ at hM
  rw [hM]
  unfold pallow pprice
  rw [ν_integral]
  unfold LB.pos JW.pos
  ring


end Planar.OK
