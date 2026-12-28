import KNBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

open JW (lin quad endCoef)
def areaC := V₀*(3*lin*16+3*quad*4+endCoef)
theorem area_pos : 0<areaC := by
  obtain ⟨ht,hl,hq,he,_⟩ := JW.constants
  unfold areaC V₀
  positivity

theorem slice_diff (hc : 0≤c) (hc' : c≤1) (ht : 0<t) (hh : t≤4) :
    delta (JW.slice 0 t) (JW.slice c t) ≤ areaC*c := by
  have hi : JW.slice 0 t ⊆ JW.slice c t := by
    rintro q ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁.1,h₁.2.trans (by linarith)⟩,⟨h₂.1,h₂.2.trans (by linarith)⟩,
      h₃.1,h₃.2.trans (by
        have hw : 0≤Warp.speed+2 := by norm_num [Warp.speed]
        linarith only [mul_nonneg hw hc])⟩
  have hw := measureReal_mono (μ:=volume) hi (body_compact _ _).measure_lt_top.ne
  apply (KT.nested (body_compact _ _) (body_compact _ _) (Or.inl hi)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hw),neg_sub,body_vol ht,JW.slice,
    JW.poly_volume hc ht.le,areaC]
  have hl := JW.constants.2.1
  have hq := JW.constants.2.2.1
  have he := JW.constants.2.2.2.1
  norm_num [FG.poly]
  have h₁ : t^2≤16 := by nlinarith
  have h₂ : c*t≤4 := by nlinarith
  have h₃ : c^2≤1 := by nlinarith
  unfold V₀
  have hp := JW.constants.1
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤Warp.V*lin*c),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤Warp.V*quad*c),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤Warp.V*endCoef*c)]

def floorM := 1/(JW.mass 0 0+1)

theorem floor_pos : 0<floorM := by
  have h := JW.mass_pos (s:=0) (by norm_num) (le_refl 0)
  unfold floorM
  positivity

theorem floor_event : ∀ᶠ c in 𝓝[>] (0:ℝ), floorM ≤ M (lawFn c) := by
  have h : Continuous (JW.mass 0) := by unfold JW.mass FG.series FG.rest;fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (h.continuousAt.eventually (eventually_lt_nhds (lt_add_one (JW.mass 0 0))))] with c hc hh
  have hp := (show 0<c from hc).le
  rw [(JW.normalized (s:=0) (by norm_num) hp).2.1]
  exact one_div_le_one_div_of_le (JW.mass_pos (by norm_num) hp) (le_of_lt hh)

end Planar.KN
