import Prefix
import Mellin

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {D E w : ℝ → ℝ} {q t b p : ℝ}

theorem radius_cont (hd : Radius D) (ht : t ∈ J) : ContinuousAt D t := by
  have hi : ContinuousOn D J := by
    simpa only [interior_Icc] using hd.concave.continuousOn_interior
  exact hi.continuousAt (isOpen_Ioo.mem_nhds ht)

theorem mix_cont (hd : Radius D) (he : Radius E) (ht : t ∈ J) : ContinuousAt (mix D E) t := by
  apply ContinuousAt.congr (((radius_cont hd ht).add (radius_cont he ht)).div_const 2)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (mix_eq _ _ hs).symm

theorem up_slope (hd : Radius D) (ht : t ∈ J) :
    ∃ d, HasDerivWithinAt D d (Ioi t) t ∧
      ∀ s ∈ Icc (0:ℝ) 1, D s ≤ D t + d*(s-t) := by
  have h := hd.concave.neg
  have ht' : t ∈ interior (Icc (0:ℝ) 1) := by rw [interior_Icc]; exact ht
  have hd' := h.hasDerivWithinAt_rightDeriv_of_mem_interior ht'
  refine ⟨-derivWithin (-D) (Ioi t) t, by simpa only [Pi.neg_apply,neg_neg] using hd'.neg, ?_⟩
  intro s hs
  rcases lt_trichotomy t s with e|e|e
  · have hk := h.rightDeriv_le_slope (interior_subset ht') hs e hd'.differentiableWithinAt
    rw [slope_def_field,Pi.neg_apply,Pi.neg_apply] at hk
    linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp hk]
  · subst s; simp
  · have hk := (h.slope_le_leftDeriv hs (interior_subset ht') e
        (h.differentiableWithinAt_Iio_of_mem_interior ht')).trans
        (h.leftDeriv_le_rightDeriv_of_mem_interior ht')
    rw [slope_def_field,Pi.neg_apply,Pi.neg_apply] at hk
    linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp hk]

theorem radius_decr (hd : Radius D) : AntitoneOn D J := by
  intro x hx y hy hxy
  obtain ⟨d,_,h⟩ := up_slope hd hx
  have he := h 0 (left_mem_Icc.mpr zero_le_one)
  rw [hd.initial] at he
  have hd0 : d ≤ 0 := nonpos_of_mul_nonpos_left (by linarith only [he,hd.upper x hx]) hx.1
  exact (h y ⟨hy.1.le,hy.2.le⟩).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd0 (sub_nonneg.mpr hxy)))

theorem mix_decr (hd : Radius D) (he : Radius E) : AntitoneOn (mix D E) J := by
  intro x hx y hy hxy
  rw [mix_eq _ _ hx,mix_eq _ _ hy]
  linarith only [radius_decr hd hx hy hxy,radius_decr he hx hy hxy]

theorem mix_jet (hd : Radius D) (he : Radius E) (ht : t ∈ J) :
    0 < mix D E t ∧ ∃ d, HasDerivWithinAt (mix D E) d (Ioi t) t ∧
      d ≤ 0 ∧ -d ≤ mix D E t/(1-t) := by
  obtain ⟨a,ha,hA⟩ := up_slope hd ht
  obtain ⟨c,hc,hC⟩ := up_slope he ht
  have x := hA 0 (left_mem_Icc.mpr zero_le_one)
  have y := hC 0 (left_mem_Icc.mpr zero_le_one)
  rw [hd.initial] at x
  rw [he.initial] at y
  have ht1 := sub_pos.mpr ht.2
  have s := hA 1 (right_mem_Icc.mpr zero_le_one)
  have v := hC 1 (right_mem_Icc.mpr zero_le_one)
  have pa := hd.terminal.trans s
  have pc := he.terminal.trans v
  have d : HasDerivWithinAt (mix D E) ((a+c)/2) (Ioi t) t := by
    apply ((ha.add hc).div_const 2).congr_of_eventuallyEq _ (mix_eq D E ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with r hr
    exact mix_eq D E hr
  refine ⟨?_, (a+c)/2,d,?_,?_⟩
  · rw [mix_eq _ _ ht]
    linarith only [mul_le_mul_of_nonneg_left x ht1.le,mul_le_mul_of_nonneg_left y ht1.le,
      mul_nonneg ht.1.le pa,mul_nonneg ht.1.le pc,ht1]
  · apply nonpos_of_mul_nonpos_left _ ht.1
    linarith only [x,y,hd.upper t ht,he.upper t ht]
  · rw [mix_eq _ _ ht,le_div_iff₀ ht1]
    linarith only [pa,pc]

/-- A supporting line at the evaluation point bounds the average, strictly
if the line misses at any point of the prefix. -/
theorem tangent_avg (hq : 0 < q) (ht : t ∈ J) (hw : Kernel q w) {d : ℝ}
    (hl : ∀ s ∈ Ioo (0:ℝ) t, w t + d*(s-t) ≤ w s) :
    0 ≤ accel q w t d ∧
    ((∃ s ∈ Ioo (0:ℝ) t, w t+d*(s-t) < w s) → 0 < accel q w t d) := by
  let a := w t-d*t
  let f := fun s => wt q (line a d) s - wt q w s
  have e : avg q (line a d) t - avg q w t =
      q * (∫ s in Ioo (0:ℝ) t, f s) / t^q := by
    rw [avg,avg,← sub_div,← mul_sub,← intervalIntegral.integral_sub
      (interval (wt_int hq (line_nice a d)) le_rfl ht.1.le ht.2.le)
      (interval hw.int le_rfl ht.1.le ht.2.le),intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  have hq1 : 0 < q+1 := by linarith
  have ep : accel q w t d = (q+1)*(avg q w t-avg q (line a d) t) := by
    rw [avg_line hq a d ht]
    unfold accel alpha a
    field_simp
    ring
  have hn (s) (hs : s ∈ Ioo (0:ℝ) t) : f s ≤ 0 := by
    unfold f wt line a
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (by linarith only [hl s hs]) (Real.rpow_nonneg hs.1.le _))
  have pow := Real.rpow_pos_of_pos ht.1 q
  rw [ep]
  constructor
  · apply mul_nonneg hq1.le
    have hnn := integral_nonpos_of_ae (μ := volume.restrict (Ioo (0:ℝ) t))
      (f:=f) (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hn s hs)
    linarith only [e, div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hq.le hnn) pow.le]
  · rintro ⟨s,hs,hh⟩
    apply mul_pos hq1
    have hfi : Integrable f (volume.restrict (Ioo (0:ℝ) t)) :=
      ((wt_int hq (line_nice a d)).sub hw.int).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2.le) le_rfl)
    have hc (x) (hx : x ∈ Ioo (0:ℝ) t) : ContinuousAt f x := by
      have h := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx.1.ne')).continuousAt
      exact (h.mul (show ContinuousAt (line a d) x by unfold line; fun_prop)).sub
        (h.mul (hw.cont x ⟨hx.1,hx.2.trans ht.2⟩))
    have hlt : f s < 0 := by
      unfold f wt line a
      exact sub_neg.mpr (mul_lt_mul_of_pos_left (by linarith only [hh])
        (Real.rpow_pos_of_pos hs.1 _))
    have hh' := strict_negative hfi hc hn hs hlt
    linarith only [e,div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq hh') pow]

end Planar.Compare
