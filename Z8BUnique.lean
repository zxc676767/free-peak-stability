import Z8BMotion
import Z8BOutside
import Z8BNumeric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem score_inside (ha : 0 < a) (hs : 0.53 < score a) : a ∈ Ioo (1/10000) (1/4) := by
  refine ⟨lt_of_not_ge fun h => (score_small ha h).not_le hs.le,lt_of_not_ge fun h => ?_⟩
  linarith only [hs,score_large h]

theorem at_max (ha : 0 < a) (hm : IsMaxOn score (Ioi 0) a) :
    a ∈ Ioo 0 (1/4) ∧ test a = K ∧ 0.53039086412 < score a := by
  have h₀ : 0.53039086412 < score a := score_lower.trans_le (hm (by norm_num : (0.032063:ℝ) ∈ Ioi 0))
  have hh := (hm.isLocalMax (Ioi_mem_nhds ha)).hasDerivAt_eq_zero (scoreD ha)
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (atom_pos a).ne')
  have hu := score_inside ha (lt_trans (by norm_num) h₀)
  exact ⟨⟨ha,hu.2⟩,(div_eq_one_iff_eq K_pos.ne').mp ht,h₀⟩

theorem compact_score : ContinuousOn score (Icc (1/10000) (1/4)) :=
  fun _ hx => (scoreD (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt

theorem optimal_parameter : ∃! a : ℝ, 0 < a ∧ IsMaxOn score (Ioi 0) a := by
  have hx : (0.032063:ℝ) ∈ Icc (1/10000) (1/4) := by norm_num
  obtain ⟨x,hi,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hx⟩ compact_score
  have hs := score_lower.trans_le (hm hx)
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hi.1
  have hg : IsMaxOn score (Ioi 0) x := by
    rw [isMaxOn_iff]
    intro y hy
    by_cases h : 0.53 < score y
    · exact hm (Ioo_subset_Icc_self (score_inside hy h))
    linarith only [hs,h]
  refine ⟨x,⟨hp,hg⟩,?_⟩
  rintro y ⟨hy,ht⟩
  obtain ⟨hx',hx'',_⟩ := at_max hp hg
  obtain ⟨hy',hy'',_⟩ := at_max hy ht
  exact test_strict.injOn hy' hx' (hy''.trans hx''.symm)

theorem score_max_iff (ha : 0 < a) :
    IsMaxOn score (Ioi 0) a ↔ a < 1/4 ∧ test a = K := by
  constructor
  · intro h
    exact ⟨(at_max ha h).1.2,(at_max ha h).2.1⟩
  rintro ⟨hb,he⟩
  obtain ⟨x,⟨hx,hg⟩,_⟩ := optimal_parameter
  have h := at_max hx hg
  have heq := test_strict.injOn ⟨ha,hb⟩ h.1 (he.trans h.2.1.symm)
  rwa [heq]


theorem extremal_score_iff (ha : 0 < a) (hm : IsMaxOn score (Ioi 0) a) {b : ℝ}
    (hb : 0 < b) : score b = score a ↔ b = a := by
  refine ⟨fun he => ?_,fun he => congrArg score he⟩
  apply optimal_parameter.unique _ ⟨ha,hm⟩
  refine ⟨hb,?_⟩
  rw [isMaxOn_iff]
  exact fun y hy => (hm hy).trans_eq he.symm

open Metric

theorem score_gap (ha : 0 < a) (hm : IsMaxOn score (Ioi 0) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c < score a ∧ ∀ b : ℝ, 0 < b → c < score b → dist b a < ε := by
  let D := Icc (1/10000:ℝ) (1/4) \ ball a ε
  have hD : IsCompact D := isCompact_Icc.diff isOpen_ball
  have h₀ : 0.53 < score a := lt_trans (by norm_num) (at_max ha hm).2.2
  by_cases hn : D.Nonempty
  · obtain ⟨y,hy,hs⟩ := hD.exists_isMaxOn hn (compact_score.mono diff_subset)
    have hp : 0 < y := lt_of_lt_of_le (by norm_num) hy.1.1
    have ht : score y < score a := by
      apply lt_of_le_of_ne (hm hp)
      intro h
      exact hy.2 (by rw [(extremal_score_iff ha hm hp).mp h];exact mem_ball_self hε)
    refine ⟨max 0.53 (score y),max_lt h₀ ht,?_⟩
    intro b hb hu
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
    exact mem_ball.mp (by
      by_contra h
      exact h₂.not_le (hs (show b ∈ D from ⟨Ioo_subset_Icc_self (score_inside hb h₁),h⟩)))
  refine ⟨0.53,h₀,?_⟩
  intro b hb hu
  exact mem_ball.mp (by
    by_contra h
    exact hn ⟨b,Ioo_subset_Icc_self (score_inside hb hu),h⟩)

theorem maximizing_iff (ha : 0 < a) (hm : IsMaxOn score (Ioi 0) a)
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n => score (b n)) atTop (𝓝 (score a)) ↔ Tendsto b atTop (𝓝 a) := by
  refine ⟨?_,fun h => (scoreD ha).continuousAt.tendsto.comp h⟩
  intro ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c,hc,h⟩ := score_gap ha hm hε
  filter_upwards [hb,ht.eventually_const_lt hc] with n hn hh
  exact h _ hn hh

end Planar.Z8B
