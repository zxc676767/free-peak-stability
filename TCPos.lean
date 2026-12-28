import TCAway
import TCCut

/-! Strict positivity of cut denominators and localizing the selected cut near the mean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

theorem right_positive (hd : Dom I) (hi : IntegrableOn f I) (hz : z ∈ I)
    (hp : ∀ t ∈ I, z < t → 0 < f t) :
    0 < ∫ t in Ioi z,f t ∂volume.restrict I := by
  rw [Measure.restrict_restrict measurableSet_Ioi]
  have hm : MeasurableSet (Ioi z ∩ I) := measurableSet_Ioi.inter hd.isOpen.measurableSet
  obtain ⟨t,ht,ht'⟩ := hd.lt hz
  have hn : (Ioi z ∩ I).Nonempty := ⟨t,ht',ht⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hm).mono fun x hx => (hp _ hx.2 hx.1).le)
    (hi.mono_set inter_subset_right)).mpr ?_
  exact ((isOpen_Ioi.inter hd.isOpen).measure_pos volume hn).trans_le
    (measure_mono fun x hx => ⟨(hp _ hx.2 hx.1).ne',hx⟩)

namespace Model
variable (h : Model I n w l)
include h

theorem headMass_pos (hz : z ∈ I) : 0 < headMass I n w z := by
  rw [headMass,Measure.restrict_restrict measurableSet_Iic]
  have hz' := h.dom.pos z hz
  obtain ⟨x,hx,hx'⟩ := exists_between hz'
  have hn : (Iio z ∩ I).Nonempty := ⟨x,hx',h.dom.lower hz hx hx'.le⟩
  have hm : MeasurableSet (Iic z ∩ I) := measurableSet_Iic.inter h.dom.isOpen.measurableSet
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hm).mono fun _ ht => (h.T_weight_pos ht.2).le)
    (h.T_int.mono_set inter_subset_right)).mpr ?_
  exact ((isOpen_Iio.inter h.dom.isOpen).measure_pos volume hn).trans_le
    (measure_mono fun _ ht => ⟨(h.T_weight_pos ht.2).ne',mem_Iic.mpr (mem_Iio.mp ht.1).le,ht.2⟩)

theorem headMass_lt_one (hz : z ∈ I) : headMass I n w z < 1 := by
  rw [← sub_pos,← h.tailMass_eq]
  exact right_positive h.dom h.T_int hz fun _ ht _ => h.T_weight_pos ht

theorem cost_pos (hz : z ∈ I) : 0 < tailCost I n w l z := by
  rcases lt_or_ge (l z) (referenceMean I n w l) with hl|hl
  · exact (mul_pos (sub_pos.mpr hl) (h.headMass_pos hz)).trans_le (h.cost_below hz)
  exact right_positive h.dom h.centered_int hz fun _ ht hzt =>
    mul_pos (sub_pos.mpr (hl.trans_lt (h.ls hz ht hzt))) (h.T_weight_pos ht)

theorem cutRatio_pos (hz : z ∈ I) : 0 < cutRatio I n w l z :=
  div_pos (mul_pos (h.headMass_pos hz) (sub_pos.mpr (h.headMass_lt_one hz))) (h.cost_pos hz)

theorem select_near (ha : a ∈ insert 0 I) (hc : c < quotient I n w l a) :
    ∃ z ∈ I, c < cutRatio I n w l z ∧ c * |l z - referenceMean I n w l| < 1 := by
  obtain ⟨z,hz,he⟩ := h.select_cut ha hc
  refine ⟨z,hz,(lt_div_iff₀ (h.cost_pos hz)).mpr he,?_⟩
  apply lt_of_mul_lt_mul_right _ (h.cost_pos hz).le
  rw [one_mul,mul_right_comm]
  rcases (abs_nonneg (l z-referenceMean I n w l)).eq_or_lt with e|e
  · rw [← e,mul_zero]; exact h.cost_pos hz
  exact (mul_lt_mul_of_pos_right he e).trans_le
    ((mul_comm _ _).trans_le (h.cost_bound hz))

end Model

end Planar.TF



