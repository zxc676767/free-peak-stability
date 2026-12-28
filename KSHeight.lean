import KSBase
import KRBound
import KRFit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

/-- Uniform lower estimate for the exact total variation infimum, including
gauges with arbitrary bodies, vertices and peak heights. -/
theorem GlobalBound.law_dist (h : GlobalBound) {b : ℝ} (hb : 0<b) (hb' : b<numerator) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), b*γ ≤ FP.dist 0 (lawFn 0 γ) := by
  have hv := constants.1
  have hu : 0<6*Warp.V := by positivity
  obtain ⟨a,ha,ha'⟩ := exists_between (mul_lt_mul_of_pos_left hb' hu)
  have hp := (mul_pos hu hb).trans ha
  have hl : b/a < 1/(6*Warp.V) := by rw [div_lt_div_iff₀ hp hu];linarith
  obtain ⟨D,hD,hd⟩ := height_fit hb
  filter_upwards [hd,peak_uniform D hl,self_mem_nhdsWithin,h (6*(1+D)) (by positivity) a ha']
    with γ hg hm hc hglob
  have hγ : 0<γ := hc
  have hf := (normalized (by norm_num : 0<1+3*(0:ℝ)) hγ.le).1
  refine FP.lower hf (by norm_num) (by norm_num) ?_
  intro g hg' he
  rcases le_total (b*γ) (tv (lawFn 0 γ) g) with hv'|hv'
  · exact hv'
  obtain ⟨η,z,F,hη,hz,hF,h₀,hgM,hG,_⟩ := hg g hg' he hv'
  obtain ⟨hi,ht⟩ := loss_height hγ hg' hgM hF h₀ hG
  have hh := hglob η z F (bounded_of_norm hη hz) hF h₀ hi
  have hp' : b/a<M g := (hm η hη).trans_eq hgM.symm
  have h₁ := mul_le_mul_of_nonneg_right hh (mul_pos hγ hg'.M_eq.1).le
  refine le_trans ?_ (h₁.trans ht)
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hp).mp hp').le hγ.le]

end Planar.JW.Patch
