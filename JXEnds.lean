import PlaneSegment

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Right-hand limit of the strict CDF, including any atom at the threshold. -/
theorem cdf_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (cdfL μ) (𝓝[>] t) (𝓝 (μ.real (Iic t))) := by
  let F := fun y : ℝ => (Iio y).indicator (fun _ => (1:ℝ))
  have he (y : ℝ) : cdfL μ y = ∫ x, F y x ∂μ := by
    simp [cdfL,F,integral_indicator_const _ measurableSet_Iio]
  rw [funext he,← integral_indicator_one measurableSet_Iic]
  apply tendsto_integral_filter_of_norm_le_const (F:=F) (f:=(Iic t).indicator (fun _ => (1:ℝ)))
  · exact Eventually.of_forall (fun _ =>
      (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
  · refine ⟨1,Eventually.of_forall fun y => Eventually.of_forall fun x => ?_⟩
    by_cases h : x < y <;> simp [F,indicator,h]
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    rcases le_or_gt x t with hx|hx
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [F,indicator,hx,hx.trans_lt (show t < y from hy)]
    · filter_upwards [(eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy
      simp [F,indicator,not_le.mpr hx,not_lt.mpr hy.le]

theorem auxiliary_atoms {D : ℝ → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t) :
    Tendsto (fun t => (D t - 1 + t)/t) (𝓝[>] 0) (𝓝 (1-μ.real {0})) ∧
    Tendsto (fun t => (D t - 1 + t)/t) (𝓝[<] 1) (𝓝 (μ.real {1})) := by
  have h0 : μ.real (Iic 0) = μ.real {0} := by
    apply measureReal_congr
    filter_upwards [hs] with x hx
    exact propext ⟨fun h => le_antisymm h hx.1,fun h => (show x = 0 from h).le⟩
  have h1 : 1-cdfL μ 1 = μ.real {1} := by
    have h : μ.real (Ici 1) = 1-cdfL μ 1 := by
      rw [cdfL,← compl_Iio,measureReal_compl measurableSet_Iio,measureReal_univ_eq_one]
    rw [← h]
    apply measureReal_congr
    filter_upwards [hs] with x hx
    exact propext ⟨fun h => le_antisymm hx.2 h,fun h => (show x = 1 from h).ge⟩
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 1-cdfL μ t = (D t - 1 + t)/t := by
    rw [he t ht,eq_div_iff ht.1.ne']
    ring
  rw [← h0,← h1]
  constructor
  · apply ((cdf_right μ 0).const_sub 1).congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    exact hz t ⟨ht,ht'⟩
  · apply ((cdfL_left μ 1).tendsto.const_sub 1).congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    exact hz t ⟨ht',ht⟩

theorem auxiliary_unique {D : ℝ → ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hs' : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t)
    (he' : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL ν t) : μ = ν := by
  have eq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : cdfL μ t = cdfL ν t :=
    mul_left_cancel₀ ht.1.ne' (sub_right_injective ((he t ht).symm.trans (he' t ht)))
  apply Measure.ext_of_Ici
  intro t
  rcases le_or_gt t 0 with ht|ht
  · have top (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, x ∈ Icc (0:ℝ) 1) :
        P (Ici t) = 1 := (mem_ae_iff_prob_eq_one measurableSet_Ici).mp
          (hP.mono fun _ h => ht.trans h.1)
    rw [top μ hs,top ν hs']
  rcases lt_or_ge 1 t with hu|hu
  · have bot (P : Measure ℝ) (hP : ∀ᵐ x ∂P, x ∈ Icc (0:ℝ) 1) : P (Ici t) = 0 :=
      measure_zero_iff_ae_nmem.mpr (hP.mono fun _ h => not_le.mpr (h.2.trans_lt hu))
    rw [bot μ hs,bot ν hs']
  have h : cdfL μ t = cdfL ν t := by
    apply tendsto_nhds_unique_of_eventuallyEq (cdfL_left μ t) (cdfL_left ν t)
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds]
      with y hy hy'
    exact eq y ⟨hy',lt_of_lt_of_le hy hu⟩
  rw [← ofReal_measureReal,← ofReal_measureReal (μ:=ν),← compl_Iio,
    measureReal_compl measurableSet_Iio,measureReal_compl measurableSet_Iio,
    measureReal_univ_eq_one,measureReal_univ_eq_one,← cdfL,← cdfL,h]

end Planar.JX
