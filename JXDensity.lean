import PlaneSegment
import Sharp
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {d F : ℝ → ℝ} {w : ℝ}

/-- A density on the open interval and a top atom, allowing a zero atom. -/
def mixed (a w : ℝ) (d : ℝ → ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo a 1)).withDensity (fun y => ENNReal.ofReal (d y)) +
    ENNReal.ofReal w • Measure.dirac 1

theorem mixed_tail (ha : a ≤ t) (ht : t ≤ 1) (hd : ContinuousOn d (Icc a 1))
    (hn : ∀ y ∈ Icc a 1, 0 ≤ d y) (hf : ∀ y ∈ Icc a 1, HasDerivAt F (d y) y)
    (hw : 0 ≤ w) :
    mixed a w d (Ici t) = ENNReal.ofReal (F 1 - F t + w) := by
  have hm : Icc t 1 ⊆ Icc a 1 := Icc_subset_Icc_left ha
  have hh : IntervalIntegrable d volume t 1 :=
    ContinuousOn.intervalIntegrable_of_Icc ht (hd.mono hm)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hf y (hm (by rwa [uIcc_of_le ht] at hy))) hh
  rw [intervalIntegral.integral_of_le ht] at he
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc t 1)] d := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact hn y (hm (Ioc_subset_Icc_self hy))
  have hs : 0 ≤ F 1 - F t := he ▸ integral_nonneg_of_ae hnn
  have hset : Ici t ∩ Ico a 1 = Ico t 1 := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans h.1,h.2⟩⟩
  rw [mixed, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ici,
    indicator_of_mem (mem_Ici.mpr ht), smul_eq_mul, Pi.one_apply, mul_one, restrict_Ioo_eq_restrict_Ico,
    withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,hset,
    restrict_Ico_eq_restrict_Ioc,← ofReal_integral_eq_lintegral_ofReal hh.1 hnn,he,
    ENNReal.ofReal_add hs hw]

theorem mixed_eq (ha : a ≤ 1) (hd : ContinuousOn d (Icc a 1))
    (hn : ∀ y ∈ Icc a 1, 0 ≤ d y) (hf : ∀ y ∈ Icc a 1, HasDerivAt F (d y) y)
    (hw : 0 ≤ w) (h1 : F 1 + w = 1) (h0 : F a = 0)
    (hS : ∀ᵐ y ∂μ, y ≤ 1) (hF : ∀ y ∈ Icc a 1, cdfL μ y = F y) :
    μ = mixed a w d := by
  have ht (z : ℝ) (hz : z ∈ Icc a 1) : μ (Ici z) = mixed a w d (Ici z) := by
    rw [mixed_tail hz.1 hz.2 hd hn hf hw,← ofReal_measureReal,← compl_Iio,
      measureReal_compl measurableSet_Iio,measureReal_univ_eq_one,← cdfL,hF _ hz]
    congr 1
    linarith
  apply Measure.ext_of_Ici
  intro y
  rcases lt_or_ge 1 y with hy|hy
  · have hzero : μ (Ici y) = 0 := by
      apply measure_zero_iff_ae_nmem.mpr
      filter_upwards [hS] with z hz
      exact not_le.mpr (hz.trans_lt hy)
    have hm : Ici y ∩ Ioo a 1 = ∅ := by
      apply eq_empty_of_forall_not_mem
      exact fun z hz => not_lt.mpr (hy.le.trans hz.1) hz.2.2
    rw [hzero,mixed,Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ici,
      indicator_of_not_mem (show (1:ℝ) ∉ Ici y from not_le.mpr hy), smul_eq_mul,mul_zero,
      withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,hm,
      Measure.restrict_empty,lintegral_zero_measure,add_zero]
  rcases le_total a y with hm|hm
  · exact ht y ⟨hm,hy⟩
  have hsmall : μ (Ici a) = 1 := by
    rw [ht _ ⟨le_rfl,ha⟩,mixed_tail le_rfl ha hd hn hf hw,h0,sub_zero,h1,ENNReal.ofReal_one]
  have hm' : μ (Ici y) = 1 :=
    le_antisymm prob_le_one (hsmall ▸ measure_mono (Ici_subset_Ici.mpr hm))
  have hsub : Ioo a 1 ⊆ Ici y := fun _ h => hm.trans h.1.le
  have he : mixed a w d (Ici y) = mixed a w d (Ici a) := by
    simp only [mixed,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,
      indicator_of_mem (mem_Ici.mpr hy),indicator_of_mem (mem_Ici.mpr ha),withDensity_apply _
        measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_right hsub, inter_eq_self_of_subset_right
        (show Ioo a 1 ⊆ Ici a from fun _ h => h.1.le)]
  rw [he,← ht _ ⟨le_rfl,ha⟩,hsmall,hm']

end Planar.JX
