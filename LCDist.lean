import LCUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {H b : ℝ}

theorem GlobalBound.law_dist (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (h : GlobalBound s c u H)
    (hb : 0<b) (hb' : b<u*H*weight0 s u) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), b*γ ≤ FP.dist s (lawFn s u γ) := by
  have hp := weight0_pos hs hu
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_iff₀ hp).mpr hb')
  have ha₀ := (div_pos hb hp).trans ha
  have hl : b/a<weight0 s u :=
    (div_lt_iff₀ ha₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp ha)
  obtain ⟨D,hD,hd⟩ := control hs hu hb
  have hey := uniform hs hu D (h (rateC u D) (rateC_pos u hD) a ha') hl
  filter_upwards [hd,hey,self_mem_nhdsWithin] with γ hg hm hcγ
  have hγ : 0<γ := hcγ
  have hf := (normalized hs hu hγ.le).1
  refine FP.lower hf (by decide) (adm hs) ?_
  intro g hg' he
  rcases le_total (b*γ) (tv (lawFn s u γ) g) with hv|hv
  · exact hv
  obtain ⟨w,K,hK,h₀,_,hG⟩ := (TD.gauges (by decide : 0<2) (adm hs) hg'.M_eq.1).mp
    ⟨hg',rfl,he⟩

  obtain ⟨hh,hw⟩ := hg g hg' hv w K hK h₀ hG
  let τ := shift (lawFn s u γ) g
  let p := Real.exp (-s*τ)
  let z := γ⁻¹ • w
  have hp' : 0<p := Real.exp_pos _
  have hz : w = γ • z := (smul_inv_smul₀ hγ.ne' w).symm
  rw [hz] at hG
  have hz' : ‖z‖ ≤ D := by
    rw [hz,norm_smul,Real.norm_of_nonneg hγ.le,mul_comm γ] at hw
    exact le_of_mul_le_mul_right hw hγ
  let η := T (-s) τ/γ
  have hη : |η| ≤ D := by
    rw [show η=T (-s) τ/γ from rfl,abs_div,abs_of_pos hγ]
    exact (div_le_iff₀ hγ).mpr hh
  obtain ⟨hi,ht⟩ := loss_height (Ioo_subset_Icc_self hc) hs hu hγ
    (show τ = shift (lawFn s u γ) g from rfl) hg' (show p=Real.exp (-s*τ) from rfl) hK h₀ hG
  obtain ⟨hglob,hw'⟩ := hm _ hh
  rw [pScale,time_T] at hglob
  rw [peakW_eq hs hu hγ rfl hg'] at hw'
  have hz₀ : (0:E) ∈ shell K 0 p := ⟨0,h₀,by simp⟩
  have hq := hglob η z _ (bounded_of_norm hη hz') (shell_solid hK hp') hz₀ hi
  have h₁ := mul_le_mul_of_nonneg_right hq (mul_pos hγ (weight_pos hs hp' hg'.M_eq.1)).le
  refine le_trans ?_ (h₁.trans ht)
  have he' : b/a<weight s p (M g) := hw'
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha₀).mp he').le hγ.le]

end Planar.LB
