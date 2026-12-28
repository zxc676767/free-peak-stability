import OKLocal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {e : ℝ}

def around (u : ℝ) := 𝓝 u ×ˢ 𝓝[>] (0:ℝ)
theorem around_le (u : ℝ) : around u ≤ 𝓝 (u,0) := by
  rw [nhds_prod_eq]
  exact prod_mono le_rfl nhdsWithin_le_nhds

theorem around_good (hu : 0<u) (s a : ℝ) :
    ∀ᶠ q in around u, 0<q.1 ∧ 0<q.2 ∧ q.2≤1 ∧ q.2*a≤1/4 ∧ -s*(q.2*a)≤1/2 := by
  have h₁ := (show Tendsto Prod.fst (around u) (𝓝 u) from tendsto_fst)
  have h₂ := (show Tendsto Prod.snd (around u) (𝓝[>] (0:ℝ)) from tendsto_snd)
  have h₃ := h₂.mono_right nhdsWithin_le_nhds
  have h₄ := h₃.mul_const a
  rw [zero_mul] at h₄
  filter_upwards [h₁.eventually_const_lt hu,h₂.eventually self_mem_nhdsWithin,
    h₃.eventually (eventually_lt_nhds zero_lt_one),
    h₄.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)),
    (h₄.const_mul (-s)).eventually (eventually_lt_nhds
      (show -s*(0:ℝ)<1/2 by norm_num))] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃.le,h₄.le,h₅.le⟩

theorem to_direct (hs : 0<1+2*s) (hu : 0<u) (hg : 0<γ)
    {w : ℝ} (h : FP.dist s (lawFn s u γ) ≤ w*γ) :
    direct s u γ ≤ w*(2*V₀ u+(1+2*s)*γ) := by
  have hv := vol_pos hu
  rw [direct,gap,LB.exact_gap hs hu hg.le,Real.sqrt_sq (by positivity),div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  field_simp
  ring

theorem upper_local (hs : 0<1+2*s) (hu : 0<u)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤d) (h₃ : Balance s u a b d)
    (hr : (1+2*s)/2 * price s u a b d < r) :
    ∀ᶠ q in around u, direct s q.1 q.2 < r := by
  obtain ⟨hx,hy⟩ := ordinary_fix hs hu hb h₃
  rw [← rate_zero hs hu] at hr
  have ht := ((local_cont hs hu a b).tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show factor s u a (bot s a b u) (top s a b u) 0 < r from
      by rwa [hx,hy]))
  have hc : ContinuousAt (fun q : ℝ×ℝ => 1+q.2*bot s a b q.1) (u,0) := by
    unfold bot rel;fun_prop (disch:=positivity)
  filter_upwards [around_good hu s a,ht,(hc.tendsto.mono_left (around_le u)).eventually
    (eventually_gt_nhds (show (0:ℝ)<1+0*bot s a b u by norm_num))] with q hq he h
  obtain ⟨hq,hγ,hγ',ha',hb'⟩ := hq
  obtain ⟨h₁,h₂⟩ := ordinary_ok hs hq a b
  exact (to_direct hs hq hγ (estimate hs hq ⟨hγ.le,hγ'⟩ ha h₁ h ha' hb' h₂)).trans_lt he

theorem upper_local₂ (hs : 0<1+2*s) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he' : 0≤e) (h₃ : Balance₂ s u b d e)
    (hr : (1+2*s)/2 * price₂ s u b d e < r) :
    ∀ᶠ q in around u, direct s q.1 q.2 < r := by
  obtain ⟨hx,hy⟩ := wall_fix hs he' h₃
  rw [← rate_zero₂ hs hu] at hr
  have ht := ((local_cont₂ hs hu b d).tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show factor₂ s u b (out s b d u) (lean s b d u) 0 < r from
      by rwa [hx,hy]))
  have hc : ContinuousAt (fun q : ℝ×ℝ => q.2*lean s b d q.1*(1+q.1)) (u,0) := by
    unfold lean out rel;fun_prop
  filter_upwards [around_good hu s b,ht,(hc.tendsto.mono_left (around_le u)).eventually
    (eventually_lt_nhds (show (0:ℝ)*lean s b d u*(1+u)<1 by norm_num))] with q hq he h
  obtain ⟨hq,hγ,hγ',ha',hb'⟩ := hq
  obtain ⟨h₁,h₂,h₄⟩ := wall_ok hs hd q.1 b
  exact (to_direct hs hq hγ (estimate₂ hs hq ⟨hγ.le,hγ'⟩ hb h₁ h₂ h.le ha' hb' h₄)).trans_lt he

variable {F L : ℝ → ℝ}

theorem range_fit (hs : 0<1+2*s) (hq : QData s F L)
    (hp : LX.Peak F L c) (hu : 0<u) (hi : Inside F L c u) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤d ∧ Balance s u a b d ∧ price s u a b d = FG.objective F L c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  have he : u*(F c/u) = FG.objective F L c := (mul_div_cancel₀ _ hu.ne').trans hc.2.1.symm
  rcases hi.1.eq_or_lt with he'|h₁
  · have h : aspect F L c=u := by
      rw [aspect,hc.2.1,he',mul_div_cancel_right₀ _ (fit hs hq hc).2.1.ne']
    rw [← h]
    exact (fit hs hq hc).2.2.2.2
  have hpos := hp.2.1.trans_eq hc.2.1
  have hg : F c < other F L c := by
    rw [other]
    apply (Real.lt_sqrt hpos.le).mpr
    rw [sq]
    have ht := mul_lt_mul_of_pos_left h₁ hpos
    linarith only [ht,mul_le_mul_of_nonneg_left hi.2 (fit hs hq hc).2.1.le]
  have hm := threshold hs (left hs) hq hp hg
  obtain ⟨⟨_,hf⟩,_⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
  obtain ⟨m,hm',em⟩ := ordinary hs hf hc' hc.2.2.2
  have ep := ordinary_one hs hf hc.1 hm
  obtain ⟨b,d,hb,hbal,heq⟩ := mix_price (u:=u) (a:=0) hs
    (by norm_num) (by ring) (by norm_num) hm' ep em
  exact ⟨0,b,d,by norm_num,hb,hbal,heq.trans (by rw [hc.2.1];ring)⟩

end Planar.OK
