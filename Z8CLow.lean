import Z8CEdge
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

theorem one_le_cost (hn : 0 < n) (h : BL.variance f ≤ Real.sqrt n) :
    1 ≤ cost f := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ : BL.variance f/n ≤ 1/Real.sqrt n := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq
      (by rw [← sq,Real.sq_sqrt hn'.le,one_mul])
  unfold cost
  linarith

def LowOK (C : ℝ) := ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
    0 < BL.variance f → BL.variance f ≤ Real.sqrt n → QC.kol f ≤ C * cost f

theorem Limit.eventually_low {p : ∀ n, Space n → ℝ} (H : Limit p a) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, BL.variance (p n) ≤ Real.sqrt n := by
  have hr := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [(H.small ha).eventually_lt_const zero_lt_one,hr] with n h₁ h₂
  exact h₁.le.trans h₂

theorem low_optimal (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    IsLeast {C | LowOK C} (Z8B.score a) := by
  constructor
  · intro n hn f hf hv hd
    have hp : 0 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
    exact (uniform_kol hn hf hv ha hm).trans (le_mul_of_one_le_right hp.le (one_le_cost hn hd))
  intro c hc
  by_contra! h
  obtain ⟨p,H⟩ := exists_limit ha
  obtain ⟨n,⟨hn,hf,hv,he⟩,hl⟩ := ((H.exceeds ha h).and (H.eventually_low ha)).exists
  exact he.not_le (hc n hn _ hf hv hl)

theorem best_admissible : Acceptable best := by
  intro n hn f hf hv
  have hc := cost_pos hn hf
  rw [← div_le_iff₀ hc]
  apply le_csInf (show {C : ℝ | Acceptable C}.Nonempty from ⟨_,admissible⟩)
  exact fun c h => (div_le_iff₀ hc).mpr (h n hn f hf hv)

theorem best_iff (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    best = Z8B.score a ↔ ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ,
        Law 0 f → Real.sqrt n < BL.variance f → QC.kol f ≤ Z8B.score a * cost f := by
  constructor
  · intro he n hn f hf hv
    rw [← he]
    exact best_admissible n hn f hf ((Real.sqrt_nonneg _).trans_lt hv)
  intro hi
  apply le_antisymm _ (best_ge ha)
  have hall : Acceptable (Z8B.score a) := by
    intro n hn f hf hv
    rcases le_or_gt (BL.variance f) (Real.sqrt n) with h|h
    · exact (low_optimal ha hm).1 n hn f hf hv h
    exact hi n hn f hf h
  apply csInf_le _ (show Z8B.score a ∈ {c | Acceptable c} from hall)
  refine ⟨Z8B.score a,?_⟩
  intro b hb
  exact (low_optimal ha hm).2 (show LowOK b from fun n hn f hf hv _ => hb n hn f hf hv)

theorem sharp_sequence (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    ∃ p : ∀ n, Space n → ℝ, Limit p a ∧
    Tendsto (fun n => BL.variance (p n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < BL.variance (p n)) ∧
    Tendsto (fun n => QC.kol (p n) / cost (p n)) atTop (𝓝 (Z8B.score a)) := by
  obtain ⟨p,H⟩ := exists_limit ha
  refine ⟨p,H,H.small ha,H.positive ha,?_⟩
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [H.exceeds ha hc] with n hn
    exact (lt_div_iff₀ (cost_pos hn.1 hn.2.1)).mpr hn.2.2.2
  intro c hc
  filter_upwards [eventually_gt_atTop 0,H.positive ha,H.eventually_low ha] with n hn hv hl
  have hf := H.law n hn
  exact lt_of_le_of_lt ((div_le_iff₀ (cost_pos hn hf)).mpr
    ((low_optimal ha hm).1 n hn _ hf hv hl)) hc

end Planar.Z8C