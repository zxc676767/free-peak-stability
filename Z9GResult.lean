import Z9GBase
import Z9GRank
import Z9GMedian
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z9G
set_option maxHeartbeats 1200000
variable {n m : ℕ} {x y a p q u : ℝ}


/-- A bound for every upper rank integral of a centered unit-rate Gamma
law normalized to have variance one. -/
theorem upper (hn : 0 < n) (p : ℝ) : G n p ≤ 0.4 := by
  apply (G_peak hn p).trans
  rw [G_cdf hn (by positivity)]
  exact c_cap hn

/-- Lower bound at the median rank. Only a CDF bracket is needed. -/
theorem median (hn : 0 < n) : L n ≤ G n (1/2) := by
  obtain ⟨hp,hq⟩ := bracket hn
  have hh := G_left hn hp hq
  rw [G_cdf hn (shift_pos hn)] at hh
  exact hh

theorem low2 : 0.37 ≤ G 2 (1/2) := L2.trans (median (by decide))

theorem low3 (hn : 3 ≤ n) : 0.38 ≤ G n (1/2) :=
  (L3.trans (L_mono (by decide) hn)).trans (median (by omega))

#print axioms upper
#print axioms low2
#print axioms low3

end Planar.Z9G