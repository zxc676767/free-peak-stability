import Z8KTreePos
import Z8KTreeNeg
import Z8CJoin

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Planar.Z8C
open ND Dimension Z8K

/-- All 1383 terminal boxes and the mathematical reduction, including the atom. -/
theorem checked_boxes : Z8F.Check := by
  apply Z8G.check_of_trees
  · simpa only [Rat.cast_zero, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using treeCoverPosRoot
  · simpa only [Rat.cast_zero, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using treeCoverNegRoot

theorem middle_bound {n : ℕ} {f : Space n → ℝ}
    (hn : 0 < n) (hf : Law 0 f)
    (hs : 1/Real.sqrt n < BL.variance f/n)
    (hu : BL.variance f/n ≤ 25/36) :
    QC.kol f ≤ 0.53 * cost f :=
  Z8F.middle checked_boxes hn hf hs hu

theorem SteinData.gap (s : SteinData) : AboveGap :=
  gap_of_data checked_boxes s

/-- This result requires the high-variance construction in the draft. -/
theorem SteinData.optimal (s : SteinData) :
    ∃ a : ℝ, a ∈ Ioo 0 (1/4) ∧ Z8B.test a = TG.K ∧
    IsMaxOn Z8B.score (Ioi 0) a ∧ best = Z8B.score a ∧
    best ∈ Ioo 0.53039086412 0.53039086413 ∧
    (∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
      0 < BL.variance f → ratio f < best) ∧
    Tendsto (fun n => sSup (ratios n)) atTop (𝓝 best) := by
  obtain ⟨a,⟨ha,ht,hm,hb⟩,_⟩ := Z8B.certified_optimum
  obtain ⟨he,hf⟩ := s.gap.global ha.1 hm
  refine ⟨a,ha,ht,hm,he,?_⟩
  rw [he]
  exact ⟨hb,hf,s.gap.dimensional ha.1 hm⟩

end Planar.Z8C
