import JSLinear

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def pairs : Filter (ℝ×ℝ) := 𝓝[{p : ℝ×ℝ | 0<p.1 ∧ p.1<p.2}] (0,0)

theorem pair_data : ∀ᶠ p in pairs, 0<p.1 ∧ p.1<p.2 := self_mem_nhdsWithin

theorem pair_first : Tendsto Prod.fst pairs (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
    pair_data.mono (fun _ h => h.1)⟩

theorem pair_last : Tendsto Prod.snd pairs (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
    pair_data.mono (fun _ h => h.1.trans h.2)⟩

theorem s_limit (hF : HasStrictDerivAt F a 0) :
    Tendsto (fun p : ℝ×ℝ => (F p.2-F p.1)/(p.2-p.1)) pairs (𝓝 a) := by
  have ht := (pair_last.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (pair_first.mono_right nhdsWithin_le_nhds)
  have hl := (HasStrictFDerivAt.isLittleO hF).comp_tendsto ht
  simp only [Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,
    smul_eq_mul] at hl
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [pair_data,isLittleO_iff.mp hl (half_pos hε)] with p hp hw
  have hh := sub_pos.mpr hp.2
  rw [Real.dist_eq,div_sub' hh.ne',abs_div,abs_of_pos hh,div_lt_iff₀ hh]
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hh.le] at hw
  exact hw.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hh)

theorem pair_small {P : ℝ → ℝ → Prop} (h : ∀ᶠ p in pairs, P p.1 p.2) :
    ∃ η>0, ∀ c d, 0<c → c<d → d<η → P c d := by
  obtain ⟨e,he,hi⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨e,he,?_⟩
  intro c d hc hd hh
  apply hi (show (c,d) ∈ _ from ⟨?_,hc,hd⟩)
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  simp only [Real.dist_eq,sub_zero,abs_of_pos hc,abs_of_pos (hc.trans hd)]
  exact ⟨hd.trans hh,hh⟩

end Planar.JS
