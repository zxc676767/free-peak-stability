import OKObserve

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}
def sharp (s : ℝ) (F L : ℝ → ℝ) (c : ℝ) := (1+2*s)/2 * FG.objective F L c

theorem strict_joint (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hout : u∉interval F L c) :
    ∃ r, r < sharp s F L c ∧ ∀ᶠ q in around u, direct s q.1 q.2 < r := by
  rw [← inside_iff hs hq hp,Inside] at hout
  unfold sharp
  rw [(at_peak hs (left hs) hq hp).2.1]
  rcases lt_or_ge (u*F (-c)) (F c) with h|h
  · obtain ⟨a,b,d,ha,hb,hbal,hlt⟩ := strict_price hs hq hp hu h
    obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
      (show 0<(1+2*s)/2 by positivity))
    exact ⟨r,hr',upper_local hs hu ha hb hbal hr⟩
  obtain ⟨b,d,e,hb,hd,he,hbal,hlt⟩ := large_price hs hq hp hu ((inv_mul_lt_iff₀ hu).mpr
    (lt_of_not_ge fun hh => hout ⟨h,hh⟩))
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
    (show 0<(1+2*s)/2 by positivity))
  exact ⟨r,hr',upper_local₂ hs hu hb hd he hbal hr⟩

theorem joint_upper (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hr : sharp s F L c < r) :
    ∀ᶠ q in around u, direct s q.1 q.2 < r := by
  by_cases hx : u∈interval F L c
  · obtain ⟨a,b,d,ha,hb,hbal,he⟩ := range_fit hs hq hp hu ((inside_iff hs hq hp).mpr hx)
    exact upper_local hs hu ha hb hbal (by rw [he];exact hr)
  obtain ⟨r',hr',he⟩ := strict_joint hs hq hp hu hx
  exact he.mono fun _ h => h.trans (hr'.trans hr)

theorem choose_joint (hs : 0<1+2*s) (hu : 0<u) :
    Tendsto (fun q : ℝ×ℝ => (q.1,chooseγ s q.1 q.2)) (around u) (around u) := by
  have h₁ : Tendsto Prod.fst (around u) (𝓝 u) := tendsto_fst
  have h₂ : Tendsto Prod.snd (around u) (𝓝[>] (0:ℝ)) := tendsto_snd
  have h₃ := (HB.adjust_limit (by decide) (adm hs)).comp h₂
  refine h₁.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have ht := ((show Continuous V₀ by unfold V₀;fun_prop).continuousAt.tendsto.comp h₁).mul
      (h₃.mono_right nhdsWithin_le_nhds)
    rw [mul_zero] at ht
    exact ht
  filter_upwards [h₁.eventually_const_lt hu,h₃.eventually self_mem_nhdsWithin] with q hq hg
  exact mul_pos (vol_pos hq) hg

theorem joint_gap (hs : 0<1+2*s) (hu : 0<u) :
    ∀ᶠ q in around u, ratio s q.1 q.2 = direct s q.1 (chooseγ s q.1 q.2) := by
  have h₂ : Tendsto Prod.snd (around u) (𝓝[>] (0:ℝ)) := tendsto_snd
  filter_upwards [around_good hu s 1,h₂.eventually
    (HB.adjust_ready (by decide) (adm hs))] with q hq he
  obtain ⟨_,hg,_,he⟩ := he
  norm_num at he
  have hv := vol_pos hq.1
  rw [direct,gap,LB.exact_gap hs hq.1 (show 0≤chooseγ s q.1 q.2 from mul_nonneg hv.le hg.le),chooseγ,
    mul_div_cancel_left₀ _ hv.ne',he,ratio,chooseγ]

end Planar.OK
