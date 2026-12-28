import FPMix

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

def intercept (α : ℝ) (A : ℝ → ℝ) := α + ∫ u in I, FH.base (A u)
def slope (β : ℝ) (A : ℝ → ℝ) := β + ∫ u in I, FH.slope (A u)

theorem base_bound (ha : 0 ≤ a) :
    FH.base a ≤ a*Real.exp (-a) + Real.exp 2*(Real.exp (-a)*a^2) := by
  by_cases hs : a^2 ≤ 2
  · have ht : a ≤ 2 := by nlinarith
    have hl := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (Real.exp_pos (-a)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
    have he := mul_le_mul_of_nonneg_left (FH.weight_le ha) ha
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg a),he,FH.base_le ha,FH.weight_le ha]
  rw [FH.base,FH.slope,if_neg hs,sub_self]
  positivity

variable (h : Mix R α β A)
include h

theorem Mix.int_base : IntegrableOn (fun u => FH.base (A u)) I := by
  refine h.mass.1.mono' (FH.base_meas.comp h.meas).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (FH.base_nn (h.nn _))]
  exact FH.base_le (h.nn _)

theorem Mix.int_slope : IntegrableOn (fun u => FH.slope (A u)) I := by
  refine h.mass.1.mono' (FH.slope_meas.comp h.meas).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (FH.slope_nn (h.nn _))]
  exact FH.slope_le (h.nn _)

theorem Mix.param :
    0 ≤ intercept α A ∧ 0 ≤ slope β A ∧ 0 ≤ FP.cost R ∧
    intercept α A + slope β A = FP.raw R 0 ∧
    intercept α A ≤ FP.bias R + Real.exp 2 * FP.cost R := by
  refine ⟨add_nonneg h.na (integral_nonneg fun _ => FH.base_nn (h.nn _)),
    add_nonneg h.nb (integral_nonneg fun _ => FH.slope_nn (h.nn _)),
    h.cost.2.symm ▸ (show 0 ≤ ∫ u in I, Real.exp (-A u)*(A u)^2 from
      integral_nonneg fun _ => by positivity),?_,?_⟩
  · rw [intercept,slope,add_add_add_comm,← integral_add h.int_base h.int_slope,h.mass.2]
    simp only [FH.base,sub_add_cancel]
  rw [intercept,h.bias.2,h.cost.2,add_assoc,← integral_const_mul,
    ← integral_add h.bias.1 (h.cost.1.const_mul (Real.exp 2))]
  exact add_le_add_left (integral_mono h.int_base (h.bias.1.add
    (h.cost.1.const_mul (Real.exp 2))) (fun u => base_bound (h.nn u))) _

end Planar.FP
