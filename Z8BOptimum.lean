import Z8BTest
import Z8BMajorant
import Z8BUnique
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

theorem probe_upper : score probe < 0.530390864129 := by
  have h := (normal_lower (by norm_num : (0:ℝ) ≤ 0.15590280522447)).trans
    (QS.Phi_inc.monotone (neg_le_neg z_bracket.2))
  have hh := div_le_div_of_nonneg_left
    (by norm_num [upperPoly,approx] : 0 ≤ upperPoly 0.15590280522447)
    (by norm_num) pi_bracket.1.le
  rw [score_eq]
  refine lt_of_le_of_lt (sub_le_sub p_bracket.2 ((sub_le_sub_left hh _).trans h)) ?_
  norm_num [upperPoly,approx]

theorem below_probe (ha : 0 < a) (hm : IsMaxOn score (Ioi 0) a) : a < probe := by
  obtain ⟨h₁,h₂,_⟩ := at_max ha hm
  have hp : probe ∈ Ioo 0 (1/4) := by norm_num [probe]
  by_contra! h
  have ht := test_strict.antitoneOn hp h₁ h
  linarith only [ht,h₂,pi_bracket.1,test_bracket.2]

theorem derivative_lb (ha : 0 < a) (hb : a ≤ probe) :
    -0.000000000005 ≤ atom a*(test a/K - 1) := by
  have hp : probe ∈ Ioo 0 (1/4) := by norm_num [probe]
  have ht := test_strict.antitoneOn ⟨ha,hb.trans_lt hp.2⟩ hp hb
  have hk : (1 - 0.000000000005) ≤ test a / K := by
    rw [le_div_iff₀ K_pos]
    linarith only [ht,test_bracket.1,pi_bracket.2]
  have he : atom a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  linarith only [he,mul_le_mul_of_nonneg_left hk (atom_pos a).le]

theorem score_upper (ha : 0 < a) : score a < 0.53039086413 := by
  obtain ⟨b,⟨hb,hm⟩,_⟩ := optimal_parameter
  have hl := below_probe hb hm
  obtain ⟨u,hu,he⟩ := TZ.mvt hl.le (fun x hx => scoreD (hb.trans_le hx.1))
  have hu' := derivative_lb (hb.trans_le hu.1) hu.2
  refine lt_of_le_of_lt (hm ha) ?_
  linarith only [he,mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hl.le),
    probe_upper,hb,show probe=0.032062883223 by rfl]

/-- Uniqueness and numerical enclosure for the auxiliary one-parameter problem. -/
theorem certified_optimum : ∃! a : ℝ, a ∈ Ioo 0 (1/4) ∧
    test a = K ∧ IsMaxOn score (Ioi 0) a ∧
    score a ∈ Ioo (0.53039086412:ℝ) 0.53039086413 := by
  obtain ⟨a,⟨ha,hm⟩,hu⟩ := optimal_parameter
  obtain ⟨h₁,h₂,h₃⟩ := at_max ha hm
  exact ⟨a,⟨h₁,h₂,hm,h₃,score_upper ha⟩,fun b h => hu b ⟨h.1.1,h.2.2.1⟩⟩

end Planar.Z8B
