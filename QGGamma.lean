import QGApprox
import QGFormula

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


def constant := 4 + 6/TG.K

theorem constant_pos : 0 < constant := by
  have hk := TG.K_pos
  unfold constant
  positivity

theorem gamma_error (hn : 0 < n) (t : ℝ) :
    |(Center.cube n).real {x | Center.W n 0 x - (n:ℝ) ≤ Real.sqrt (n:ℝ)*t} -
      QC.Phi t| ≤ constant / Real.sqrt (n:ℝ) := by
  have hc : (Center.cube n).real {x | Center.W n 0 x - (n:ℝ) ≤ Real.sqrt (n:ℝ)*t} =
      TL.F n 0 ((n:ℝ)+Real.sqrt (n:ℝ)*t) := by
    rw [TL.F,← BP.U_law_eq hn (by simp)]
    simp only [Ref.T,if_true,Measure.real]
    rw [Measure.map_apply (Center.W_measurable n 0) measurableSet_Iic]
    simp only [preimage,Iic,mem_setOf_eq,sub_le_iff_le_add,add_comm (n:ℝ)]
  rw [hc,cdf_formula hn,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have hh := div_le_div_of_nonneg_right (height_le hn) hp.le
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (height_pos hn).le hp.le) (shape_nonneg _ _))]
  refine (add_le_add (head_error hn t)
    ((mul_le_of_le_one_right (div_nonneg (height_pos hn).le hp.le)
      (shape_peak hn t)).trans hh)).trans_eq ?_
  unfold err constant
  ring

end Planar.QG
