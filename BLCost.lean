import BPBase
import CXCompare

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

/-- Strictness survives arbitrary zero intervals, including an initial zero interval. -/
theorem strict_cost (hd : Balanced D) (h : Pattern D a b) (hc : 0 ≤ c)
    (hne : ¬ D =ᵐ[volume] 0) : 0 < rightCost D c a := by
  by_contra! he
  have hl : 0 ≤ᵐ[volume.restrict (Iio a)] (fun t => D t * (a+c-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    exact mul_nonneg (h.left _ ht) (sub_nonneg.mpr
      ((show t < a from ht).le.trans (le_add_of_nonneg_right hc)))
  have hz := le_antisymm he (hd.left_cost h le_rfl hc)
  rw [hd.left_form] at hz
  have hh := (ae_restrict_iff' measurableSet_Iio).mp
    ((integral_eq_zero_iff_of_nonneg_ae hl (hd.left_int c a).integrableOn).mp hz)
  have hp : 0 ≤ᵐ[volume] (fun t => D t * (t-b-0)) := by
    filter_upwards [hh,ae_ne_real a,ae_ne_real b] with t ht ha hb
    simp only [sub_zero,Pi.zero_apply]
    rcases lt_or_gt_of_ne hb with htb|htb
    · rcases lt_or_gt_of_ne ha with hta|hta
      · have e : D t = 0 := (mul_eq_zero.mp (ht hta)).resolve_right
          (sub_pos.mpr (hta.trans_le (le_add_of_nonneg_right hc))).ne'
        rw [e,zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (h.mid _ ⟨hta,htb⟩) (sub_nonpos.mpr htb.le)
    exact mul_nonneg (h.right _ htb) (sub_nonneg.mpr htb.le)
  apply hne
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp (hd.cost_int b 0)).mp
    (hd.cost_zero b 0),ae_ne_real b] with t ht hb
  exact (mul_eq_zero.mp ht).resolve_right (by rw [sub_zero]; exact sub_ne_zero.mpr hb)

end Planar.BL
