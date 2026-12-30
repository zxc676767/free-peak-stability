import Z8CIff
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ} 

def ratio (f : Space n → ℝ) := QC.kol f / cost f

def AboveGap : Prop := ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
    Real.sqrt n < BL.variance f → QC.kol f ≤ 0.53 * cost f

theorem low_strict (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hl : BL.variance f ≤ Real.sqrt n) : ratio f < Z8B.score a := by
  rw [ratio,div_lt_iff₀ (cost_pos hn hf)]
  have hp : 0 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
  exact (strict_kol hn hf hv ha hm).trans_le (le_mul_of_one_le_right hp.le (one_le_cost hn hl))

theorem AboveGap.global (h : AboveGap)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    best = Z8B.score a ∧
    ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
      0 < BL.variance f → ratio f < Z8B.score a := by
  have hp : 0.53 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
  constructor
  · apply (best_iff ha hm).mpr
    intro n hn f hf hv
    exact (h n hn f hf hv).trans (mul_le_mul_of_nonneg_right hp.le (cost_pos hn hf).le)
  intro n hn f hf hv
  rcases le_or_gt (BL.variance f) (Real.sqrt n) with hl|hh
  · exact low_strict hn hf hv ha hm hl
  exact ((div_le_iff₀ (cost_pos hn hf)).mpr (h n hn f hf hh)).trans_lt hp

theorem Weak.ratio_limit (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hw : Weak g a) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a)) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have h₀ := ((QS.sqrt_top.comp h).const_div_atTop 1).add
    (tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((hw.small hf hv ha).div_atTop h))
  have hc : Tendsto (fun j => cost (g j)) atTop (𝓝 1) := by
    simpa [cost,Function.comp_def] using h₀
  have h₁ := (hw.maximal hn hf hv ha hm).div hc one_ne_zero
  rwa [div_one] at h₁

theorem low_classification (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hl : ∀ᶠ j in atTop, BL.variance (g j) ≤ Real.sqrt (N j))
    (hr : Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a))) :
    Tendsto N atTop atTop ∧ Weak g a := by
  have hp : 0 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
  have hk : Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds
    · filter_upwards [hl] with j hj
      have h₀ := (abs_nonneg _).trans (QC.kol_ge (hf j) 0)
      exact div_le_self h₀ (one_le_cost (hn j) hj)
    exact Eventually.of_forall fun j => uniform_kol (hn j) (hf j) (hv j) ha hm
  have hw := weak_of_maximal hn hf hv ha hm hk
  refine ⟨?_,hw⟩
  have hc : Tendsto (fun j => cost (g j)) atTop (𝓝 1) := by
    have he := hk.div hr hp.ne'
    rw [div_self hp.ne'] at he
    apply he.congr'
    filter_upwards [hk.eventually_const_lt hp] with j hj
    exact div_div_cancel₀ hj.ne'
  have hv₀ := hw.small hf hv ha
  have ht := (hc.sub (tendsto_const_nhds (x:=(1:ℝ)))).add hv₀
  norm_num only [sub_self,zero_add] at ht
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [ht.eventually_lt_const
    (show (0:ℝ) < 1/Real.sqrt ((m:ℝ)+1) by positivity)] with j hj
  by_contra! h
  have h₀ : 1 ≤ (N j:ℝ) := by exact_mod_cast hn j
  have h₁ : (N j:ℝ) ≤ (m:ℝ)+1 := by
    have e : (N j:ℝ) < m := by exact_mod_cast h
    linarith
  have h₂ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (zero_lt_one.trans_le h₀))
    (Real.sqrt_le_sqrt h₁)
  have h₃ := div_le_self (hv j).le h₀
  unfold cost at hj
  linarith only [h₂,h₃,hj]

theorem AboveGap.classification (h : AboveGap)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ Weak g a := by
  refine ⟨fun hr => low_classification hn hf hv ha hm ?_ hr,
    fun hx => hx.2.ratio_limit hn hf hv ha hm hx.1⟩
  have hp : 0.53 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
  filter_upwards [hr.eventually_const_lt hp] with j hj
  by_contra! hh
  exact hj.not_le ((div_le_iff₀ (cost_pos (hn j) (hf j))).mpr (h _ (hn j) _ (hf j) hh))

end Planar.Z8C