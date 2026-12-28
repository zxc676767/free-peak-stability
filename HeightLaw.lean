import Layer
import Core

/-! Realization of the height distribution for any auxiliary law.
An independent uniform variable U makes the strict CDF of the clipped
maximum min(1, max(A,U)) equal to t·Pr(A<t) on the open interval.
The minimum of two independent copies squares its survival function. -/

noncomputable section
open MeasureTheory Set
namespace Planar

theorem height_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t)^2 := by
  letI : IsProbabilityMeasure unitM := by
    constructor
    simp [unitM, Real.volume_Ioo]
  let A := fun z : ℝ × ℝ => min 1 (max z.1 z.2)
  have hA : Measurable A := measurable_const.min (measurable_fst.max measurable_snd)
  let m := (μ.prod unitM).map A
  letI : IsProbabilityMeasure m := isProbabilityMeasure_map hA.aemeasurable
  have hs : ∀ᵐ x ∂m, x ∈ Ioc (0:ℝ) 1 := by
    unfold m
    rw [ae_map_iff hA.aemeasurable
      (show MeasurableSet {x | x ∈ Ioc (0:ℝ) 1} from measurableSet_Ioc)]
    have hu : ∀ᵐ z ∂μ.prod unitM, z.2 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hu] with z hz
    exact ⟨lt_min zero_lt_one (hz.1.trans_le (le_max_right _ _)), min_le_left _ _⟩
  have hc (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : m.real (Ici t) = 1 - t * cdfL μ t := by
    have e : A ⁻¹' Iio t = (Iio t) ×ˢ (Iio t) := by
      ext z
      change min 1 (max z.1 z.2) < t ↔ z.1 < t ∧ z.2 < t
      rw [min_lt_iff, or_iff_right (not_lt_of_ge ht.2.le), max_lt_iff]
    have hu : unitM.real (Iio t) = t := by
      rw [measureReal_restrict_apply' measurableSet_Ioo, Iio_inter_Ioo, min_eq_left ht.2.le,
        Real.volume_real_Ioo, sub_zero, max_eq_left ht.1.le]
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, measureReal_univ_eq_one]
    unfold m
    rw [map_measureReal_apply hA measurableSet_Iio, e, measureReal_prod_prod, hu, mul_comm, cdfL]
  let X := fun z : ℝ × ℝ => min z.1 z.2
  have hm : Measurable X := measurable_fst.min measurable_snd
  refine ⟨(m.prod m).map X, isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable
      (show MeasurableSet {x | x ∈ Ioc (0:ℝ) 1} from measurableSet_Ioc)]
    have hl : ∀ᵐ z ∂m.prod m, z.1 ∈ Ioc (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hs
    have hr : ∀ᵐ z ∂m.prod m, z.2 ∈ Ioc (0:ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae hs
    filter_upwards [hl,hr] with z h h'
    exact ⟨lt_min h.1 h'.1, (min_le_left _ _).trans h.2⟩
  · intro t ht
    have e : X ⁻¹' Ici t = (Ici t) ×ˢ (Ici t) := by
      ext z
      exact (le_min_iff : t ≤ min z.1 z.2 ↔ t ≤ z.1 ∧ t ≤ z.2)
    rw [map_measureReal_apply hm measurableSet_Ici, e, measureReal_prod_prod, hc t ht, sq]

end Planar
