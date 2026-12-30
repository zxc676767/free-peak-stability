import Z8KCertificate
import Z8CRestricted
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

/-- This is unconditional, with the range of the assertion in Covered. -/
theorem verified_optimum :
    ∃ a : ℝ, a ∈ Ioo 0 (1/4) ∧ Z8B.test a = TG.K ∧
    IsMaxOn Z8B.score (Ioi 0) a ∧
    Z8B.score a ∈ Ioo 0.53039086412 0.53039086413 ∧
    IsLeast {c | CoveredOK c} (Z8B.score a) ∧
    Z8B.score a ≤ best ∧
    ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f → 0 < BL.variance f →
      Covered f → ratio f < Z8B.score a := by
  obtain ⟨a,⟨ha,ht,hm,hb⟩,_⟩ := Z8B.certified_optimum
  exact ⟨a,ha,ht,hm,hb,covered_best checked_boxes ha.1 hm,best_ge ha.1,
    fun _ hn _ hf hv h => covered_strict checked_boxes ha.1 hm hn hf hv h⟩

theorem verified_classification (ha : 0 < a)
    (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j)) (h : ∀ᶠ j in atTop, Covered (g j)) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ Weak g a ∧ Strong g a ∧
      Tendsto (fun j => BL.variance (g j)) atTop (𝓝 0) := by
  rw [covered_criterion checked_boxes ha hm hn hf hv h]
  exact ⟨fun ⟨hN,hw⟩ => ⟨hN,hw,hw.strong hn hf hv ha,hw.small hf hv ha⟩,
    fun ⟨hN,hw,_⟩ => ⟨hN,hw⟩⟩

end Planar.Z8C
