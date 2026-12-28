import LCDist

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {H b ε : ℝ}

def chooseγ (s u ε : ℝ) := V₀ u*HB.adjust 2 s ε

theorem under_budget (hs : 0<1+2*s) (hu : 0<u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε ∧ 0<chooseγ s u ε ∧ 2*V₀ u*Real.sqrt ε ≤ chooseγ s u ε ∧
      V.errorV s (lawFn s u (chooseγ s u ε)) = ε := by
  have hv := vol_pos hu
  filter_upwards [HB.adjust_ready (by decide : 0<2) (adm hs)] with ε he
  obtain ⟨he,hc,hl,hv'⟩ := he
  norm_num at hl hv'
  have hg : 0<chooseγ s u ε := mul_pos hv hc
  refine ⟨he,hg,?_,?_⟩
  · unfold chooseγ
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hv.le
  rw [exact_gap hs hu hg.le,chooseγ,mul_div_cancel_left₀ _ hv.ne']
  exact hv'

theorem choose_limit (hs : 0<1+2*s) (hu : 0<u) :
    Tendsto (chooseγ s u) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht := ((HB.adjust_limit (by decide) (adm hs)).mono_right
    nhdsWithin_le_nhds).const_mul (V₀ u)
  rw [mul_zero] at ht
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,(under_budget hs hu).mono fun _ h => h.2.1⟩

theorem coefficient (hs : 0<1+2*s) (hu : 0<u) :
    u*H*weight0 s u*(2*V₀ u) = (1+2*s)/2*(u*H) := by
  have hj : FG.J 2 s 0 = (2/(1+2*s))*FG.J 1 s 0 := by
    have h := FG.J_next (n:=1) (s:=s) (adm hs)
    norm_num at h
    rw [h]
    ring
  have hv := vol_pos hu
  have h₁ := J1pos hs
  rw [weight0,weight,mass,hj,zero_mul,add_zero]
  field_simp
  ring

theorem GlobalBound.witness (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (h : GlobalBound s c u H)
    (hH : 0<H) (hr : r<(1+2*s)/2*(u*H)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Law s (lawFn s u (chooseγ s u ε)) ∧
      V.errorV s (lawFn s u (chooseγ s u ε))=ε ∧
      r < FP.dist s (lawFn s u (chooseγ s u ε)) / Real.sqrt ε := by
  have hv := vol_pos hu
  have hp : 0 < 2*V₀ u := by positivity
  rw [← coefficient hs hu] at hr
  have hw := weight0_pos hs hu
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ((div_lt_iff₀ hp).mpr hr)
    (show 0<u*H*weight0 s u by positivity))
  obtain ⟨hr',hb₀⟩ := max_lt_iff.mp hb
  filter_upwards [under_budget hs hu,
    (choose_limit hs hu).eventually (h.law_dist hs hc hu hb₀ hb')] with ε hε hw'
  obtain ⟨he,hγ,hg,hg'⟩ := hε
  have ht := Real.sqrt_pos.mpr he
  refine ⟨(normalized hs hu hγ.le).1,hg',(lt_div_iff₀ ht).mpr ?_⟩
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hr') ht
  rw [mul_assoc] at hl
  exact hl.trans_le ((mul_le_mul_of_nonneg_left hg hb₀.le).trans hw')

end Planar.LB
