import Layer
import Core

/-! Pointwise conclusions for strict distribution functions on the open unit interval. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem cdfL_ae_upgrade {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (0:ℝ) 1))
    (he : ∀ᵐ t ∂unitM, cdfL μ t = f t) :
    ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = f t := by
  intro t ht
  have hleft : ContinuousWithinAt f (Iio t) t :=
    (hf.continuousAt (isOpen_Ioo.mem_nhds ht)).continuousWithinAt
  refine tendsto_nhds_unique_of_frequently_eq (cdfL_left μ t) hleft ?_
  intro hne
  obtain ⟨a, ha, hac⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).mp hne
  have hn : unitM (Ioo a t) = 0 := measure_mono_null hac (ae_iff.mp he)
  have hsub : Ioo a t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.1 ht.2.le
  unfold unitM at hn
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hn
  exact not_le_of_gt (sub_pos.mpr ha.2) hn

omit [IsProbabilityMeasure μ] in
theorem cdfL_endpoints (he : ∀ᵐ x ∂μ, x = 0 ∨ x = 1) :
    ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = cdfL μ (1/2) := by
  intro t ht
  apply measureReal_congr
  filter_upwards [he] with x hx
  apply propext
  change x ∈ Iio t ↔ x ∈ Iio ((1:ℝ)/2)
  rcases hx with rfl|rfl
  · simp [ht.1]
  · norm_num [not_lt.mpr ht.2.le]

theorem cdfL_scale_one {x c : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge x t) :
    cdfL μ 1 = c * (1-x) := by
  have hcon : ContinuousAt (fun t => c * hinge x t) (1:ℝ) := by
    unfold hinge
    fun_prop (disch := norm_num)
  have h : cdfL μ 1 = c * hinge x 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (cdfL_left μ 1) hcon.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds] with y hy hy'
    exact he y ⟨hy',hy⟩
  simpa only [hinge, div_one, max_eq_left (sub_nonneg.mpr hx.2.le)] using h

theorem cdfL_scale_bound {x c : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge x t) :
    c * (1-x) ≤ 1 := by
  rw [← cdfL_scale_one hx he]
  exact (cdfL_mem μ 1).2

theorem cdfL_atom_one {x c : ℝ} (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge x t) :
    μ.real {1} = 1 - c * (1-x) := by
  have h : μ.real {1} = μ.real (Iio 1)ᶜ := by
    apply measureReal_congr
    filter_upwards [hs] with u hu
    apply propext
    change u ∈ ({1} : Set ℝ) ↔ u ∈ (Iio 1)ᶜ
    simp only [mem_singleton_iff, mem_compl_iff, mem_Iio, not_lt]
    exact ⟨fun e => e.ge, fun e => le_antisymm hu.2 e⟩
  rw [h, measureReal_compl measurableSet_Iio, measureReal_univ_eq_one, ← cdfL_scale_one hx he]
  rfl

end Planar
