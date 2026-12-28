import XSFit
import XSLoss
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}
theorem small (w : ℝ) (hs : 0<1+2*s) (hu : 0<u) (D : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) (hr : r<weight0 s u) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ d, |d|≤D*γ → P (pScale s d*γ) ∧ r<peakW s u (w*γ) d := by
  have h₁ : Tendsto Prod.fst near (𝓝[>] (0:ℝ)) := tendsto_fst
  have h₂ : Tendsto Prod.snd near (𝓝 (0:ℝ)) := tendsto_snd
  have hγ := h₁.mono_right nhdsWithin_le_nhds
  have ht := (time_cont (-s)).tendsto.comp h₂
  have he : time (-s) 0=0 := by simp [time]
  rw [he] at ht
  have hp : Tendsto (fun q => pScale s q.2) near (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (ht.const_mul (-s)).rexp

  have hw : Tendsto (fun q => peakW s u (w*q.1) q.2) near (𝓝 (weight0 s u)) := by
    have hc : Continuous (mass s u) := by unfold mass;fun_prop
    have hw := hγ.const_mul w
    rw [mul_zero] at hw
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).div ((hc.tendsto 0).comp hw)
      (mass_pos hs hu le_rfl).ne').mul ht.rexp
    rw [Real.exp_zero,mul_one] at h
    exact (h.mul_const (FG.J 1 s 0)).div (hp.const_mul 2) (by norm_num)
  have hx : Tendsto (fun q => pScale s q.2*q.1) near (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hp.mul hγ,?_⟩
    exact (h₁.eventually self_mem_nhdsWithin).mono fun q hq => mul_pos (Real.exp_pos _) hq
  exact thin D ((hx.eventually hP).and (hw.eventually (eventually_gt_nhds hr)))


theorem law_dist (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1) (S : KG.Profile A)
    (hv : volume.real A=1) (hz : 0∈A) (h : XR.GlobalBound s c A a)
    (hb : 0<b) (hb' : b<a*weight0 s 1) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ f, Tile s A γ f → b*γ ≤ FP.dist s f := by
  have hp := weight0_pos hs one_pos
  obtain ⟨a',ha,ha'⟩ := exists_between ((div_lt_iff₀ hp).mpr hb')
  have ha₀ := (div_pos hb hp).trans ha
  have hl : b/a'<weight0 s 1 :=
    (div_lt_iff₀ ha₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp ha)
  have hW := S.pos
  have hV : volume.real (pull A) = V₀ 1 := by rw [vol_pull S.compact,hv]; norm_num [V₀]
  obtain ⟨D,hD,hd⟩ := control (solid S hv) hV (show 0∈pull A from hz)
    hs one_pos (div_pos hb hW)
  have hey := small S.width hs one_pos (D*S.width) (h _ (mul_pos hD hW) a' ha') hl
  have ht : Tendsto (fun γ => S.width*γ) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have hi : Tendsto (fun γ : ℝ => γ) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul S.width,
      eventually_mem_nhdsWithin.mono fun _ h₁ => mul_pos hW h₁⟩
  filter_upwards [ht.eventually hd,hey,self_mem_nhdsWithin] with γ hg hm hcγ
  intro f H
  have hγ : 0<γ := hcγ
  have hf := H.law
  refine FP.lower hf (by decide) (adm hs) ?_
  intro g hg' he
  rcases le_total (b*γ) (tv f g) with hv₂|hv₂
  · exact hv₂
  obtain ⟨w,K,hK,h₀,_,hG⟩ := (TD.gauges (by decide : 0<2) (adm hs) hg'.M_eq.1).mp
    ⟨hg',rfl,he⟩

  obtain ⟨hh,hw⟩ := hg f (reference H hs S hv hγ.le) g hg'
    (by rwa [←mul_assoc,div_mul_cancel₀ _ hW.ne']) w K hK h₀ hG
  rw [←mul_assoc] at hh hw
  let τ := shift f g
  let p := Real.exp (-s*τ)
  let z := γ⁻¹ • w
  have hp' : 0<p := Real.exp_pos _
  have hz : w = γ • z := (smul_inv_smul₀ hγ.ne' w).symm
  rw [hz] at hG
  have hz' : ‖z‖ ≤ D*S.width := by
    rw [hz,norm_smul,Real.norm_of_nonneg hγ.le,mul_comm γ] at hw
    exact le_of_mul_le_mul_right hw hγ
  let η := T (-s) τ/γ
  have hη : |η| ≤ D*S.width := by
    rw [show η=T (-s) τ/γ from rfl,abs_div,abs_of_pos hγ]
    exact (div_le_iff₀ hγ).mpr hh
  obtain ⟨hi,ht⟩ := loss_height S.compact (Ioo_subset_Icc_self hc) hs H hγ
    (show τ = shift f g from rfl) hg' (show p=Real.exp (-s*τ) from rfl) hK h₀ hG
  obtain ⟨hglob,hw'⟩ := hm _ hh
  rw [pScale,time_T] at hglob
  have hw₀ : peakW s 1 (S.width*γ) (T (-s) τ)=weight s p (M g) := by
    rw [peakW,pScale,time_T,← H.peak hs S hv hγ.le]
    unfold p τ shift
    rw [Real.exp_sub,Real.exp_log hg'.M_eq.1,Real.exp_log hf.M_eq.1,mul_div_cancel₀ _ hf.M_eq.1.ne']
  rw [hw₀] at hw'
  have hz₀ : (0:E) ∈ shell K 0 p := ⟨0,h₀,by simp⟩
  have hq := hglob η z _ hη
    (by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le z 0).trans hz')
    (by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le z 1).trans hz') (shell_solid hK hp') hz₀ hi
  have h₁ := mul_le_mul_of_nonneg_right hq (mul_pos hγ (weight_pos hs hp' hg'.M_eq.1)).le
  refine le_trans ?_ (h₁.trans ht)
  have he' : b/a'<weight s p (M g) := hw'
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha₀).mp he').le hγ.le]


end Planar.XS
