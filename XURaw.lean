import XUClass

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref
variable {n : ℕ} {A B K : Set (Space n)} {x z : Space n}
  {a b c d r t u v s y : ℝ} {f g : Space n → ℝ}

theorem raw (A B : Set (Space n)) (ht : 0<t) (hu : 0<u) (hd : 0<d) :
    delta ((t+2*u)⁻¹ • A) ((t+2*u)⁻¹ • B)/d ≤ delta A B / (d*t^n) := by
  have h : 0<t+2*u := by positivity
  rw [←origin_shell A,←origin_shell B,delta_shell _ _ _ (inv_pos.mpr h),inv_pow,
    inv_mul_eq_div,mul_comm d,←div_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (delta_nn ..)
    (pow_pos ht _) (pow_le_pow_left₀ ht.le (le_add_of_nonneg_right (by positivity)) _)) hd.le

end Planar.XU
