import FSNearGap
import FSFarGap
import FSArm

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

/-- Every fixed interval away from the origin admits a relative gap,
including sequences that approach the branch cutoff from either side. -/
theorem uniform_gap (hs : 0 < 1+s) {η : ℝ} (he : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : ℝ, η ≤ l →
      penalty s l ≤ (1-r)*(Real.exp (-((1+s)*l))*l^2) := by
  obtain ⟨r,hr,hr'⟩ := near_uniform hs he
  obtain ⟨q,hq,hq'⟩ := far_uniform hs
  refine ⟨min r q,lt_min hr hq,?_⟩
  intro l hl
  have hp : 0 ≤ Real.exp (-((1+s)*l))*l^2 := by positivity
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
  change FSH.error s l ≤ _
  by_cases hc : (1+s)*l^2 ≤ 2
  · exact (hr' l hl hc).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left r q) _) hp) (by norm_num))
  exact (hq' l (he.trans_le hl).le hc).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right r q) _) hp) (by norm_num))

end Planar.FS
