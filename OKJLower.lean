import OKGlobal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ} {D H : ℝ}

theorem joint_thin (D : ℝ) {P : (ℝ×ℝ) × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝 ((u,(0:ℝ)),(0:ℝ)), P q) :
    ∀ᶠ q in around u, ∀ d, |d|≤D*q.2 → P (q,d) := by
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,W,hW,h⟩ := eventually_prod_iff.mp h
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hW
  have ht := (show Tendsto Prod.snd (around u) (𝓝 (0:ℝ)) from
    (show Tendsto Prod.snd (around u) (𝓝[>] (0:ℝ)) from tendsto_snd).mono_right
      nhdsWithin_le_nhds).const_mul D
  rw [mul_zero] at ht
  filter_upwards [hA.filter_mono (around_le u),ht.eventually (eventually_lt_nhds hδ)]
    with q hq he
  intro d hd
  exact h hq (hδ' (by rw [Real.dist_eq,sub_zero]; exact hd.trans_lt he))

theorem joint_uniform (hs : 0<1+2*s) (hu : 0<u) (hr : r<weight0 s u)
    (ht : ∀ᶠ q in 𝓝 (u,(0:ℝ)), 0<q.2 → LocalTest s c a D q.1 q.2) :
    ∀ᶠ q in around u, ∀ d, |d|≤D*q.2 → (0<q.2 → LocalTest s c a D q.1 (pScale s d*q.2)) ∧
      r<peakW s q.1 q.2 d := by
  refine joint_thin D (P:=fun p => (0<p.1.2 → LocalTest s c a D p.1.1 (pScale s p.2*p.1.2)) ∧
      r<peakW s p.1.1 p.1.2 p.2) ?_
  let o := ((u,(0:ℝ)),(0:ℝ))
  have h₁ : ContinuousAt (fun p : (ℝ×ℝ)×ℝ => time (-s) p.2) o :=
    (show ContinuousAt (time (-s)) o.2 from time_cont (-s)).comp continuousAt_snd
  have h₂ : ContinuousAt (fun p : (ℝ×ℝ)×ℝ => pScale s p.2) o := by
    unfold pScale;fun_prop
  have hh : ContinuousAt (fun p : (ℝ×ℝ)×ℝ => peakW s p.1.1 p.1.2 p.2) o := by
    have hm : ContinuousAt (fun p : (ℝ×ℝ)×ℝ => (1:ℝ)/LB.mass s p.1.1 p.1.2) o :=
      continuousAt_const.div (by unfold LB.mass V₀;fun_prop) (mass_pos hs hu le_rfl).ne'
    unfold peakW LB.weight
    have h₃ : 0<pScale s o.2 := Real.exp_pos _
    fun_prop (disch:=positivity)
  have hq : ContinuousAt (fun p : (ℝ×ℝ)×ℝ => (p.1.1,pScale s p.2*p.1.2)) o := by
    fun_prop
  have he : peakW s u 0 0 = weight0 s u := by simp [peakW,pScale,weight0,time]
  have hx := hq.tendsto
  simp only [o,mul_zero] at hx
  filter_upwards [hx.eventually ht,hh.eventually (eventually_gt_nhds (hr.trans_eq he.symm))]
    with p hp hw
  exact ⟨fun hg => hp (mul_pos (Real.exp_pos _) hg),hw⟩

theorem joint_law (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (hH : 0<H)
    (hP : ∀ᶠ v in 𝓝 u, Prices s c v H)
    (hb : 0<b) (hb' : b<u*H*weight0 s u) :
    ∀ᶠ q in around u, b*q.2 ≤ FP.dist s (lawFn s q.1 q.2) := by
  have hp := weight0_pos hs hu
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_iff₀ hp).mpr hb')
  have ha₀ := (div_pos hb hp).trans ha
  have hl : b/a<weight0 s u :=
    (div_lt_iff₀ ha₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp ha)
  obtain ⟨D,hD,hd⟩ := joint_control hs hu hb
  have hey := joint_uniform hs hu hl (joint_global hs hc hu hH hD ha' hP)
  filter_upwards [hd,hey,around_good hu s 0] with q hg hm hcγ
  obtain ⟨v,γ⟩ := q
  dsimp only at hg hm hcγ ⊢
  have hv' := hcγ.1
  have hγ := hcγ.2.1
  have hf := (normalized hs hv' hγ.le).1
  refine FP.lower hf (by decide) (adm hs) ?_
  intro g hg' he
  rcases le_total (b*γ) (tv (lawFn s v γ) g) with hv|hv
  · exact hv
  obtain ⟨w,K,hK,h₀,_,hG⟩ := (TD.gauges (by decide : 0<2) (adm hs) hg'.M_eq.1).mp
    ⟨hg',rfl,he⟩

  obtain ⟨hh,hw⟩ := hg g hg' hv w K hK h₀ hG
  let τ := shift (lawFn s v γ) g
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
  obtain ⟨hi,ht⟩ := loss_height (Ioo_subset_Icc_self hc) hs hv' hγ
    (show τ = shift (lawFn s v γ) g from rfl) hg' (show p=Real.exp (-s*τ) from rfl) hK h₀ hG
  obtain ⟨hglob,hw'⟩ := hm _ hh
  rw [pScale,time_T] at hglob
  rw [peakW_eq hs hv' hγ rfl hg'] at hw'
  have hz₀ : (0:E) ∈ shell K 0 p := ⟨0,h₀,by simp⟩
  have hq := hglob hγ η z _ (bounded_of_norm hη hz') (shell_solid hK hp') hz₀ hi
  have h₁ := mul_le_mul_of_nonneg_right hq (mul_pos hγ (weight_pos hs hp' hg'.M_eq.1)).le
  refine le_trans ?_ (h₁.trans ht)
  have he' : b/a<weight s p (M g) := hw'
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha₀).mp he').le hγ.le]


end Planar.OK
