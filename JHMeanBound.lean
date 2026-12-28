import JHCap
import JHFourth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem below_abs (hn : 0 < n) (ha : 0 < cut n t) :
    |∫ z, U n z ∂below n t| ≤ 1/F n (cut n t) := by
  apply abs_integral_le_integral_abs.trans
  rw [below,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← Measure.real,← F,
    inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (below_mass hn ha).le
  exact (setIntegral_le_integral (U_int_raw hn).abs
    (Eventually.of_forall fun x => abs_nonneg _)).trans (U_abs_bound hn)

theorem below_bound (hn : 0 < n) (ha : 0 < cut n t)
    {l r : ℝ} (hf : QC.Phi l/2 ≤ F n (cut n t)) (ht : t ≤ r) :
    ∀ᵐ x ∂below n t, U n x - (∫ z, U n z ∂below n t) ≤ r + 2/QC.Phi l := by
  have hp := phi_pos l
  have hb := one_div_le_one_div_of_le (half_pos hp) hf
  rw [show 1/(QC.Phi l/2) = 2/QC.Phi l by ring] at hb
  have he := (neg_le_abs _).trans ((below_abs hn ha).trans hb)
  filter_upwards [below_cap n t] with x hx
  rw [sub_eq_add_neg]
  exact add_le_add (((cut_iff hn t x).mpr hx.2).trans ht) he

end Planar.JH
