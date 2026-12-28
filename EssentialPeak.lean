import PlaneSegment
import PlaneReverse
import Mathlib.MeasureTheory.Function.EssSup

/-! The normalizing maximum is also the essential supremum, including
when the peak lies on the boundary of the support. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
variable {s : ℝ} {f : Plane → ℝ}

theorem SDensity.above_pos (h : SDensity s f) (hs : 0 < s)
    {a : ℝ} (ha : a < peakValue f) : 0 < volume {x | a < f x} := by
  have hM := h.peak_pos hs
  obtain ⟨u,hu,hU⟩ := exists_between (max_lt ha hM)
  have hu0 := (le_max_right _ _).trans_lt hu
  have hua := (le_max_left _ _).trans_lt hu
  let t := u^s / (peakValue f)^s
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hM _)
  have ht1 : t < 1 := (div_lt_one (Real.rpow_pos_of_pos hM _)).mpr
    (Real.rpow_lt_rpow hu0.le hU hs)
  have g := h.toShape_spec hs
  have hb := (g.slice_body ht.le (g.radius_pos ⟨ht.le,ht1⟩)).pos
  rw [slice_pos _ ht] at hb
  have hm : 0 < volume (level (toShape s f) t) := by
    by_contra! he
    simp [area,Measure.real,nonpos_iff_eq_zero.mp he] at hb
  refine hm.trans_le (measure_mono ?_)
  intro x hx
  change u^s / (peakValue f)^s ≤ (f x)^s / (peakValue f)^s at hx
  have hu' := (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hM s)).mp hx
  exact hua.trans_le (le_of_not_gt fun hxu =>
    (Real.rpow_lt_rpow (h.nonneg x) hxu hs).not_le hu')

theorem SDensity.peak_essential (h : SDensity s f) (hs : 0 < s) :
    essSup f volume = peakValue f := by
  rw [essSup_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_,?_⟩
  · obtain ⟨z,_,hm⟩ := h.peak hs
    change volume {x | peakValue f < f x} = 0
    have he : {x | peakValue f < f x} = ∅ := by
      ext x
      simp [peakValue_eq hm,not_lt.mpr (hm x)]
    rw [he,measure_empty]
  · exact fun _ ha => le_of_not_gt fun ht => (h.above_pos hs ht).ne' ha

end Planar.Geometry
