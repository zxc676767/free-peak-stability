import OKJLower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}

theorem joint_lower (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hk : u∈interval F L c) (hr : r<sharp s F L c) :
    ∀ᶠ q in around u, r<ratio s q.1 q.2 := by
  obtain ⟨h₁,h₂⟩ := (inside_iff hs hq hp).mpr hk
  have hc := at_peak hs (left hs) hq hp
  have hf := hp.2.1.trans_eq hc.2.1
  have hr' : r<(1+2*s)/2*(u*(F c/u)) := by
    rw [mul_div_cancel₀ _ hu.ne',← hc.2.1]
    exact hr
  have hw := div_pos hf hu
  obtain ⟨H,hH,hH'⟩ := exists_between (max_lt hw
    ((div_lt_iff₀ (show 0<(1+2*s)/2*u by positivity)).mpr
      (by linarith only [hr'] : r<F c/u*((1+2*s)/2*u))))
  obtain ⟨hH₀,hr''⟩ := max_lt_iff.mp hH
  have hHa : u*H<F c := by rw [mul_comm];exact (lt_div_iff₀ hu).mp hH'
  have hHb : H<F (-c) := lt_of_mul_lt_mul_left (hHa.trans_le h₁) hu.le
  have hHc : u^2*H<L (-c) := by
    rw [sq,mul_assoc]
    exact (mul_lt_mul_of_pos_left hHa hu).trans_le h₂
  have ht := near_prices hs hq hp.1 hu hH₀ hHb hHa hHc
  have h₃ : r<u*H*weight0 s u*(2*V₀ u) := by
    rw [coefficient hs hu]
    linarith only [(div_lt_iff₀ (show 0<(1+2*s)/2*u by positivity)).mp hr'']
  have hv := vol_pos hu
  have hw' := weight0_pos hs hu
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ((div_lt_iff₀
    (show 0<2*V₀ u by positivity)).mpr h₃)
      (show 0<u*H*weight0 s u by positivity))
  obtain ⟨hr',hb₀⟩ := max_lt_iff.mp hb
  have hbc : ContinuousAt (fun v => b*(2*V₀ v)) u := by unfold V₀;fun_prop
  have hbt := hbc.eventually (eventually_gt_nhds
    ((div_lt_iff₀ (show 0<2*V₀ u by positivity)).mp hr'))
  have h₄ : Tendsto Prod.fst (around u) (𝓝 u) := tendsto_fst
  have h₅ : Tendsto Prod.snd (around u) (𝓝[>] (0:ℝ)) := tendsto_snd
  filter_upwards [h₄.eventually hbt,h₄.eventually_const_lt hu,
    h₅.eventually (HB.adjust_ready (by decide) (adm hs)),
    (choose_joint hs hu).eventually (joint_law hs hp.1 hu hH₀ ht hb₀ hb')] with q hq hq' he hz
  obtain ⟨he,_,hl,_⟩ := he
  norm_num at hl
  have hr'' := Real.sqrt_pos.mpr he
  rw [ratio,lt_div_iff₀ hr'']
  refine lt_of_lt_of_le ?_ hz
  have h₆ := mul_le_mul_of_nonneg_left hl (mul_pos hb₀ (vol_pos hq')).le
  unfold chooseγ
  linarith only [h₆,mul_lt_mul_of_pos_right hq hr'']

end Planar.OK
