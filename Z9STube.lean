import Z9SBase
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


def tube : Set ((ℝ × ℝ) × ℝ) := {p | p.2 ∈ Ico (-p.1.2) (-p.1.1)}
def fiber (t : ℝ) : Set (ℝ × ℝ) := {z | t ∈ Ico (-z.2) (-z.1)}
def fill (ν : Measure (ℝ × ℝ)) :=
  ((ν.prod (volume : Measure ℝ)).restrict tube).map Prod.snd

theorem tube_meas : MeasurableSet tube :=
  (measurableSet_le (measurable_snd.comp measurable_fst).neg measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst).neg)

theorem fiber_meas (t : ℝ) : MeasurableSet (fiber t) :=
  (measurableSet_le measurable_snd.neg measurable_const).inter
    (measurableSet_lt measurable_const measurable_fst.neg)

variable [IsProbabilityMeasure ν]

theorem fill_measure (hm : 0 < m) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    ENNReal.ofReal m • fill ν =
    volume.withDensity (fun t => ENNReal.ofReal (m*ν.real (fiber t))) := by
  ext A hA
  rw [Measure.smul_apply,smul_eq_mul,fill,Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_snd hA),
    Measure.prod_apply_symm ((measurable_snd hA).inter tube_meas),
    withDensity_apply _ hA,←lintegral_indicator hA,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have he : ((fun z => (z,t)) ⁻¹' (Prod.snd ⁻¹' A ∩ tube)) =
      if t ∈ A then fiber t else ∅ := by
    ext z
    by_cases h : t ∈ A <;> simp [fiber,tube,h]
  rw [he]
  by_cases h : t ∈ A
  · rw [if_pos h,indicator_of_mem h,ENNReal.ofReal_mul hm.le,ofReal_measureReal]
  rw [if_neg h,indicator_of_not_mem h,measure_empty,mul_zero]

theorem fill_integral {F : ℝ → ℝ} (hi : Integrable F (fill ν)) :
    Integrable (gapInterval F) ν ∧
      (∫ x, F x ∂fill ν) = ∫ z, gapInterval F z ∂ν := by
  have h₁ := hi.comp_aemeasurable measurable_snd.aemeasurable
  have h₂ := (integrable_indicator_iff tube_meas).mpr h₁
  have he : (fun z : ℝ × ℝ => ∫ t, tube.indicator (F ∘ Prod.snd) (z,t)) =
      gapInterval F := by
    ext z
    have hg : (fun t => tube.indicator (F ∘ Prod.snd) (z,t)) =
        (Ico (-z.2) (-z.1)).indicator F := by
      ext s
      by_cases h : s ∈ Ico (-z.2) (-z.1)
      · rw [indicator_of_mem (show (z,s) ∈ tube from h),indicator_of_mem h]
        rfl
      rw [indicator_of_not_mem (show (z,s) ∉ tube from h),indicator_of_not_mem h]
    rw [hg,integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc]
    rfl
  rw [←he]
  refine ⟨h₂.integral_prod_left,?_⟩
  rw [fill,integral_map measurable_snd.aemeasurable hi.aestronglyMeasurable,
    ←integral_prod _ h₂,integral_indicator tube_meas]
  rfl

theorem primitive_of_fill (hm : 0 < m) (he : Q = ENNReal.ofReal m • fill ν) :
    Primitive Q ν m := by
  intro F hi
  rw [he,integrable_smul_measure (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top] at hi
  obtain ⟨hj,hv⟩ := fill_integral hi
  refine ⟨hj,?_⟩
  rw [he,integral_smul_measure,ENNReal.toReal_ofReal hm.le,smul_eq_mul,hv]

end Planar.Z9S