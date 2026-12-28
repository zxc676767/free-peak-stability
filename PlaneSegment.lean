import PlaneRadius
import PlaneLaw

/-! Equality on any linear segment of the normalized radius.
A zero-area last level is proved to be a singleton using the uniqueness
of the center of an intermediate homothety. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry
variable {g : Plane → ℝ} {u v r t : ℝ}

theorem slice_nest (hu : 0 ≤ u) (huv : u ≤ v) : slice g v ⊆ slice g u := by
  rcases huv.eq_or_lt with he|hlt
  · rw [he]
  rw [slice_pos _ (hu.trans_lt hlt)]
  rcases hu.eq_or_lt with he|hp
  · rw [← he,slice_zero]
    exact (level_sub g (hu.trans_lt hlt)).trans subset_closure
  rw [slice_pos _ hp]
  exact fun _ hx => huv.trans hx

namespace Shape
variable (h : Shape g)
include h

theorem radius_left (ht : 0 < t) : ContinuousWithinAt (radius g) (Iio t) t := by
  letI := h.height_prob
  have eq (y : ℝ) (hy : 0 < y) :
      radius g y = Real.sqrt (1 - cdfL (heightLaw g) y) := by
    rw [cdfL,← measureReal_univ_eq_one (μ:=heightLaw g),← measureReal_compl measurableSet_Iio,
      compl_Iio,h.height_tail hy,Real.sqrt_sq (radius_nonneg _ _)]
  change Tendsto (radius g) (𝓝[<] t) (𝓝 (radius g t))
  rw [eq t ht]
  have hc : ContinuousWithinAt (fun y => Real.sqrt (1 - cdfL (heightLaw g) y)) (Iio t) t :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.sub (cdfL_left (heightLaw g) t))
  apply hc.tendsto.congr'
  filter_upwards [(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with y hy
  exact (eq y hy).symm

theorem extend {f : ℝ → ℝ} (h0 : f 0 = 1) (hc : ContinuousAt f 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = f t) :
    ∀ t ∈ Icc (0:ℝ) 1, radius g t = f t := by
  intro t ht
  rcases ht.1.eq_or_lt with h0'|hp
  · simp [← h0',radius,h0]
  rcases ht.2.eq_or_lt with h1|hu
  · subst t
    refine tendsto_nhds_unique_of_eventuallyEq (h.radius_left zero_lt_one)
      hc.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact he y ⟨hy',hy⟩
  · exact he t ⟨hp,hu⟩

theorem radius_pos (ht : t ∈ Ico (0:ℝ) 1) : 0 < radius g t := by
  have hc := h.radius_spec.concave.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,h.radius_spec.initial] at hc
  linarith only [hc, ht.2,mul_nonneg ht.1 h.radius_spec.terminal]

theorem flat_slice (ht : t ∈ Icc (0:ℝ) 1) (he : radius g t = 1) :
    slice g t = closure (positive g) := by
  have sub : slice g t ⊆ closure (positive g) := by
    rw [← slice_zero]
    exact slice_nest le_rfl ht.1
  exact (h.body.eq_of_subset (h.slice_compact ht.1) sub
    (by rw [h.slice_area ht.1, he,one_pow,one_mul])).symm

variable (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
  (he : ∀ t ∈ Icc u v, radius g t = radius g u * (1-(1-r)*((t-u)/(v-u))))
include hu huv hv he

omit huv hv in
private theorem ratio_area (ht : t ∈ Icc u v) :
    area (slice g t) = (1-(1-r)*((t-u)/(v-u)))^2 * area (slice g u) := by
  rw [h.slice_area (hu.trans ht.1),h.slice_area hu,he t ht]
  ring

private theorem final_center (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ slice g u, dilate (slice g u) z r ⊆ slice g v := by
  have hp := h.radius_pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu,huv.trans_le hv⟩)
  have hk := h.slice_body hu hp
  have hl := h.slice_ne (show v ∈ Icc (0:ℝ) 1 from ⟨hu.trans huv.le,hv⟩)
  have hsub : slice g v ⊆ slice g u := slice_nest hu huv.le
  have h₀ := sub_pos.mpr huv
  have harea := h.ratio_area hu he (right_mem_Icc.mpr huv.le)
  rw [div_self h₀.ne',mul_one,sub_sub_cancel] at harea
  rcases hr.1.eq_or_lt with h0|hr0
  · obtain ⟨z,hz⟩ := hl
    refine ⟨z,hsub hz,?_⟩
    rw [← h0,dilate_zero hk.nonempty]
    exact singleton_subset_iff.mpr hz
  rcases hr.2.eq_or_lt with h1|hr1
  · obtain ⟨z,hz⟩ := hk.nonempty
    refine ⟨z,hz,?_⟩
    rw [h1,dilate_one]
    have eq := hk.eq_of_subset (h.slice_compact (hu.trans huv.le)) hsub
      (by rw [harea,h1,one_pow,one_mul])
    exact eq.subset
  have hl' : Body (slice g v) := ⟨h.slice_compact (hu.trans huv.le),
    h.slice_convex (hu.trans huv.le),by rw [harea]; exact mul_pos (sq_pos_of_pos hr0) hk.pos⟩
  let m := (1/2:ℝ)*u+(1/2:ℝ)*v
  have hm : m ∈ Icc u v := by unfold m; constructor <;> linarith
  have em : (m-u)/(v-u) = 1/2 := by
    apply (div_eq_iff h₀.ne').mpr
    unfold m
    ring
  have hmarea := h.ratio_area hu he hm
  rw [em] at hmarea
  have hmix := h.slice_mix hu (hu.trans huv.le) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨z,hz⟩ := homothety_of_equality hk hl' (h.slice_compact (hu.trans hm.1))
    (h.slice_convex (hu.trans hm.1)) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) hmix (show r ∈ Ioo (0:ℝ) 1 from ⟨hr0,hr1⟩) harea
    (by rw [hmarea]; exact le_of_eq (by ring))
  exact ⟨z,hk.center_mem hr1 (hz.symm.subset.trans hsub),hz.symm.subset⟩

private theorem from_final_center {z : Plane} (hz : dilate (slice g u) z r ⊆ slice g v)
    (ht : t ∈ Icc u v) (hp : 0 < 1-(1-r)*((t-u)/(v-u))) :
    slice g t = dilate (slice g u) z (1-(1-r)*((t-u)/(v-u))) := by
  have h0 := hu.trans ht.1
  have hpos := h.radius_pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu,huv.trans_le hv⟩)
  have htpos : 0 < radius g t := by rw [he t ht]; exact mul_pos hpos hp
  refine (h.slice_body h0 htpos).eq_of_subset (dilate_compact (h.slice_compact hu) _ _)
    ?_ (by rw [area_dilate,h.ratio_area hu he ht])
  let b := (t-u)/(v-u)
  have hbp : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr huv).le
  have hbu : b ≤ 1 := (div_le_one (sub_pos.mpr huv)).mpr (by linarith [ht.2])
  rintro _ ⟨x,hx,rfl⟩
  have hm := h.slice_mix hu (hu.trans huv.le) (sub_nonneg.mpr hbu) hbp (by ring)
    x hx (hom z r x) (hz (mem_image_of_mem _ hx))
  have eb : (1-b)*u+b*v = t := by
    have hc : b*(v-u) = t-u := div_mul_cancel₀ _ (sub_pos.mpr huv).ne'
    linarith only [hc]
  have ec : (1-b) • x + b • hom z r x = hom z (1-(1-r)*b) x := by
    ext <;> simp [hom] <;> ring
  rw [eb,ec] at hm
  exact hm

omit hu huv hv he in
theorem segment_exists (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hr : r ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Icc u v, radius g t = radius g u * (1-(1-r)*((t-u)/(v-u)))) :
    ∃ z ∈ slice g u, ∀ t ∈ Icc u v,
      slice g t = dilate (slice g u) z (1-(1-r)*((t-u)/(v-u))) := by
  obtain ⟨z,hz,hz'⟩ := h.final_center hu huv hv he hr
  refine ⟨z,hz,?_⟩
  intro t ht
  have h0 := sub_pos.mpr huv
  have hel := h.from_final_center hu huv hv he hz' ht
  rcases ht.2.eq_or_lt with heq|ht'
  · subst t
    rw [div_self h0.ne',mul_one,sub_sub_cancel] at hel ⊢
    rcases hr.1.eq_or_lt with hr0|hr0
    · have hk := h.slice_body hu (h.radius_pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu,huv.trans_le hv⟩))
      rw [← hr0,dilate_zero hk.nonempty] at hz' ⊢
      refine Subset.antisymm ?_ hz'
      intro y hy
      have hy' : dilate (slice g u) y r ⊆ slice g v := by
        rw [← hr0,dilate_zero hk.nonempty]
        exact singleton_subset_iff.mpr hy
      have hz'' : dilate (slice g u) z r ⊆ slice g v := by
        rw [← hr0,dilate_zero hk.nonempty]
        exact hz'
      let m := (u+v)/2
      have hm : m ∈ Icc u v := by unfold m; constructor <;> linarith
      have em : 1-(1-r)*((m-u)/(v-u)) = 1/2 := by
        have e : (m-u)/(v-u) = 1/2 := (div_eq_iff h0.ne').mpr (by unfold m; ring)
        rw [e,← hr0]
        norm_num
      have hme : 1-(1-r)*((m-u)/(v-u)) ∈ Ico (0:ℝ) 1 := by rw [em]; norm_num
      have hp : 0 < 1-(1-r)*((m-u)/(v-u)) := by rw [em]; norm_num
      exact hk.center_unique hme
        ((h.from_final_center hu huv hv he hy' hm hp).symm.trans
          (h.from_final_center hu huv hv he hz'' hm hp))
    exact hel hr0
  apply hel
  have hlt : (t-u)/(v-u) < 1 := (div_lt_one h0).mpr (by linarith)
  have hnn : 0 ≤ (t-u)/(v-u) := div_nonneg (sub_nonneg.mpr ht.1) h0.le
  exact sub_pos.mpr ((mul_le_of_le_one_left hnn (sub_le_self _ hr.1)).trans_lt hlt)

omit hu huv hv he in
theorem segment (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hr : r ∈ Ico (0:ℝ) 1)
    (he : ∀ t ∈ Icc u v, radius g t = radius g u * (1-(1-r)*((t-u)/(v-u)))) :
    ∃! z, z ∈ slice g u ∧ ∀ t ∈ Icc u v,
      slice g t = dilate (slice g u) z (1-(1-r)*((t-u)/(v-u))) := by
  obtain ⟨z,hz,heq⟩ := h.segment_exists hu huv hv (show r ∈ Icc (0:ℝ) 1 from
    ⟨hr.1,hr.2.le⟩) he
  refine ⟨z,⟨hz,heq⟩,?_⟩
  rintro y ⟨_,hy⟩
  have hk := h.slice_body hu (h.radius_pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu,huv.trans_le hv⟩))
  have hlast := (hy v (right_mem_Icc.mpr huv.le)).symm.trans (heq v (right_mem_Icc.mpr huv.le))
  rw [div_self (sub_pos.mpr huv).ne',mul_one,sub_sub_cancel] at hlast
  exact hk.center_unique hr hlast

end Shape
end Planar.Geometry
