import Z8CJoin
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

def Covered (f : Space n → ℝ) : Prop :=
  BL.variance f ≤ Real.sqrt n ∨ BL.variance f/n ≤ 25/36

def CoveredOK (C : ℝ) : Prop := ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ,
    Law 0 f → 0 < BL.variance f → Covered f → QC.kol f ≤ C * cost f

theorem between_ratio (hc : Z8F.Check) (hn : 0 < n) (hf : Law 0 f)
    (h : Covered f) (hv : Real.sqrt n < BL.variance f) :
    ratio f ≤ 0.53 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 1/Real.sqrt n < BL.variance f/n := by
    rw [div_lt_div_iff₀ (by positivity) hn', one_mul]
    exact lt_of_eq_of_lt (by rw [← sq,Real.sq_sqrt hn'.le])
      (mul_lt_mul_of_pos_right hv (Real.sqrt_pos.mpr hn'))
  rw [ratio,div_le_iff₀ (cost_pos hn hf)]
  exact Z8F.middle hc hn hf hs (h.resolve_left (not_le_of_gt hv))

theorem covered_strict (hc : Z8F.Check) (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (h : Covered f) : ratio f < Z8B.score a := by
  rcases le_or_gt (BL.variance f) (Real.sqrt n) with hl|hh
  · exact low_strict hn hf hv ha hm hl
  exact (between_ratio hc hn hf h hh).trans_lt
    (lt_trans (by norm_num) (Z8B.at_max ha hm).2.2)

theorem covered_best (hc : Z8F.Check) (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    IsLeast {C | CoveredOK C} (Z8B.score a) := by
  constructor
  · intro n hn f hf hv h
    exact ((div_lt_iff₀ (cost_pos hn hf)).mp
      (covered_strict hc ha hm hn hf hv h)).le
  intro c h
  exact (low_optimal ha hm).2
    (show LowOK c from fun n hn f hf hv hl => h n hn f hf hv (Or.inl hl))

theorem covered_criterion (hc : Z8F.Check) (ha : 0 < a)
    (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j)) (h : ∀ᶠ j in atTop, Covered (g j)) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ Weak g a := by
  refine ⟨fun hr => low_classification hn hf hv ha hm ?_ hr,
    fun hx => hx.2.ratio_limit hn hf hv ha hm hx.1⟩
  have hp : 0.53 < Z8B.score a := lt_trans (by norm_num) (Z8B.at_max ha hm).2.2
  filter_upwards [hr.eventually_const_lt hp,h] with j hj hu
  exact le_of_not_gt fun hh => not_le_of_gt hj (between_ratio hc (hn j) (hf j) hu hh)

end Planar.Z8C
