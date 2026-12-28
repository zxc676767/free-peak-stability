import TCBase

/-! A bound on the cut ratio outside the interval centred at the mean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem cost_below (hz : z ∈ I) :
    (referenceMean I n w l - l z) * headMass I n w z ≤ tailCost I n w l z := by
  let B := referenceMean I n w l
  have hi : IntegrableOn (fun t => (B-l t) * (T I n w t*w t)) I := by
    apply h.centered_int.integrable.neg.congr
    filter_upwards with t
    simp only [Pi.neg_apply,B]; ring
  rw [h.cost_left,headMass,← integral_const_mul]
  refine integral_mono_ae (h.T_int.integrable.const_mul _).integrableOn hi.integrable.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic,
    ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (h.ls.monotoneOn ht' hz ht) _)
    (h.T_weight_pos ht').le

theorem cost_above (hz : z ∈ I) :
    (l z-referenceMean I n w l)*(1-headMass I n w z) ≤ tailCost I n w l z := by
  rw [← h.tailMass_eq,tailCost,← integral_const_mul]
  refine integral_mono_ae (h.T_int.integrable.const_mul _).integrableOn
    h.centered_int.integrable.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (ae_restrict_mem h.dom.isOpen.measurableSet)] with t ht ht'
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (h.ls hz ht' ht).le _)
    (h.T_weight_pos ht').le

theorem cost_bound (hz : z ∈ I) :
    |l z - referenceMean I n w l| * (headMass I n w z * (1 - headMass I n w z)) ≤
      tailCost I n w l z := by
  obtain ⟨h₀,h₁⟩ := h.headMass_bounds z
  rcases le_total (l z) (referenceMean I n w l) with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right h₀ (sub_le_self 1 h₀)) (sub_nonneg.mpr hl)) (h.cost_below hz)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sub_nonneg.mpr h₁) h₁) (sub_nonneg.mpr hl)) (h.cost_above hz)

end Model

end Planar.TF

