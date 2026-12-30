import Z8BPoint
import Z8BMinorant
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC


/-- A fully rational lower certificate, with Taylor bounds for the exponential
and the Gaussian integral.  The decimal literals here are exact rationals. -/
theorem score_lower : 0.53039086412 < score 0.032063 := by
  have hρ : 0.15590309217 ≤
      (0.032063-1+Real.exp (-0.032063)) /
        Real.sqrt (1-2*0.032063*Real.exp (-0.032063)-Real.exp (-0.032063)^2) :=
    argument exponent
  have hp := (QS.Phi_inc.monotone (neg_le_neg hρ)).trans
    (normal_upper (by norm_num : (0:ℝ) ≤ 0.15590309217))
  have hr : 0.53039086412 <
      0.96844556808648754 - (1/2 - approx 0.15590309217 / 2.506628274632) := by
    norm_num [approx]
  have hh := div_le_div_of_nonneg_left
    (by norm_num [approx] : 0 ≤ approx 0.15590309217) K_pos K_upper
  rw [score, neg_div]
  exact hr.trans_le (sub_le_sub exponent.1 (hp.trans (sub_le_sub_left hh _)))

end Planar.Z8B
