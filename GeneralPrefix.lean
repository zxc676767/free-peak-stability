import GeneralBarrier
import GeneralLeft

/-! General prefix comparison under the paper's two orthogonality
conditions. No derivative of the weight w is assumed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {q b : ℝ} {z B w : ℝ → ℝ}

private theorem mono_knot (hb : b ∈ J) (hc : ∀ t ∈ J, ContinuousAt z t)
    (hl : MonotoneOn z (Ioo 0 b)) : MonotoneOn z (Ioc 0 b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl|he
  · exact le_rfl
  have hx' : x ∈ Ioo 0 b := ⟨hx.1,he.trans_le hy.2⟩
  rcases hy.2.eq_or_lt with h|h
  · rw [h]
    apply ge_of_tendsto ((hc b hb).continuousWithinAt (s:=Iio b)).tendsto
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hx'.2).filter_mono nhdsWithin_le_nhds] with t ht hxt
    exact hl hx' ⟨hx.1.trans hxt,ht⟩ hxt.le
  · exact hl hx' ⟨hy.1,h⟩ hxy

private theorem terminal_bound (hb : b ∈ J)
    (hc : ConvexOn ℝ (Icc b 1) B) (h1 : B 1 ≤ 0)
    (he : ∀ t ∈ Ico b 1, B t = t*z t) {x y : ℝ}
    (hx : b ≤ x) (hxy : x < y) (hy : y < 1) :
    y*z y ≤ (1-y)/(1-x) * (x*z x) := by
  have hx' := hxy.trans hy
  let u := (1-y)/(1-x)
  let v := (y-x)/(1-x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx'.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hx'.le)
  have hn := (sub_pos.mpr hx').ne'
  have huv : u+v = 1 := by unfold u v; field_simp
  have hpt : u*x+v*1 = y := by unfold u v; field_simp; ring
  have h := hc.2 (show x ∈ Icc b 1 from ⟨hx,hx'.le⟩)
    (right_mem_Icc.mpr hb.2.le) hu hv huv
  simp only [smul_eq_mul,hpt] at h
  rw [he y ⟨hx.trans hxy.le,hy⟩,he x ⟨hx,hx'⟩] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv h1))

theorem general_crossing (hb : b ∈ J) (hq : 0 < q) (hz : Nice z)
    (hc : ∀ t ∈ J, ContinuousAt z t)
    (h₀ : rho q z = 0) (h₁ : piM q z = 0) (hne : ¬ ∀ t ∈ J, z t = 0)
    (hl : MonotoneOn z (Ioo 0 b))
    (hc' : ConvexOn ℝ (Icc b 1) B) (h1 : B 1 ≤ 0)
    (he : ∀ t ∈ Ico b 1, B t = t*z t) :
    ∃ y ∈ Ioo b 1, (∀ t ∈ Ioo b y, 0 ≤ z t) ∧ z y = 0 ∧
      (∀ t ∈ Ioo y 1, z t ≤ 0) ∧ ∃ t ∈ Ioo b y, 0 < z t := by
  have hne' : ¬ ∀ᵐ t ∂unitM, z t = 0 := by
    intro h
    have h' : EqOn z (fun _ => 0) J :=
      Measure.eqOn_Ioo_of_ae_eq volume h
        (fun t ht => (hc t ht).continuousWithinAt) continuousOn_const
    exact hne (fun _ ht => h' ht)
  have hr (x y : ℝ) (hx : b ≤ x) (hxy : x < y) (hy : y < 1) (h : z x ≤ 0) :
      z y ≤ 0 := by
    have hp := hb.1.trans_le hx
    apply nonpos_of_mul_nonpos_right _ (hp.trans hxy)
    exact (terminal_bound hb hc' h1 he hx hxy hy).trans (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (hxy.trans hy).le))
      (mul_nonpos_of_nonneg_of_nonpos hp.le h))
  have hs (x y : ℝ) (hx : b ≤ x) (hxy : x < y) (hy : y < 1) (h : z x < 0) :
      z y < 0 := by
    have hp := hb.1.trans_le hx
    apply neg_of_mul_neg_right _ (hp.trans hxy).le
    exact (terminal_bound hb hc' h1 he hx hxy hy).trans_lt (mul_neg_of_pos_of_neg
      (div_pos (sub_pos.mpr hy) (sub_pos.mpr (hxy.trans hy)))
      (mul_neg_of_pos_of_neg hp h))
  obtain ⟨hp,hn⟩ := pattern_signs hb hq hz h₀ h₁ hne' (mono_knot hb hc hl) hr
  exact pattern_root hb hc hp hn hr hs

theorem prefix_of_nice (hb : b ∈ J) (hq : 0 < q) (hz : Nice z)
    (hc : ∀ t ∈ J, ContinuousAt z t)
    (h₀ : rho q z = 0) (h₁ : piM q z = 0) (hne : ¬ ∀ t ∈ J, z t = 0)
    (hlft : MonotoneOn z (Ioo 0 b))
    (hc' : ConvexOn ℝ (Icc b 1) B) (hb1 : B 1 ≤ 0)
    (heq : ∀ t ∈ Ico b 1, B t = t*z t)
    (hw : Kernel q w) (ha : ConvexOn ℝ J (avg q w)) :
    (∫ t in J, z t * wt q w t) ≤ 0 ∧
      (StrictConvexOn ℝ (Ioo b 1) (avg q w) → (∫ t in J, z t * wt q w t) < 0) := by
  obtain ⟨y,hy,hp,he,hn,x,hx,hpx⟩ := general_crossing hb hq hz hc h₀ h₁ hne hlft hc' hb1 heq
  obtain ⟨a,m,h0,h1,hl,_,hr,hst⟩ := hw.barrier ha hq hb ⟨hb.1.trans hy.1,hy.2⟩ hy.1
  let f := wt q (fun t => w t - line a m t)
  have hf : Integrable f unitM := by
    have e : f = (wt q w) - (wt q (line a m)) := by
      ext t; simp only [f,wt,mul_sub,Pi.sub_apply]
    rw [e]
    exact hw.int.sub (wt_int hq (line_nice a m))
  have hi := mul_int hf hz
  have hleft : (∫ t in (0:ℝ)..b, z t*f t) ≤ 0 := by
    have hbp := Real.rpow_pos_of_pos hb.1 q
    have e : (∫ t in (0:ℝ)..b, f t) = 0 := by
      unfold avg at h1
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hbp.ne')).resolve_left hq.ne'
    have u (t) (ht : t ∈ Ioc (0:ℝ) b) : 0 ≤ ∫ s in (0:ℝ)..t, f s := by
      have h := (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 q)).mp (h0 t ht)
      rw [zero_mul] at h
      exact nonneg_of_mul_nonneg_right h hq
    exact monotone_prefix hb hz hlft hf e u
  have hright : (∫ t in b..(1:ℝ), z t*f t) ≤ 0 ∧
      (StrictConvexOn ℝ (Ioo b 1) (avg q w) → (∫ t in b..(1:ℝ), z t*f t) < 0) := by
    rw [intervalIntegral.integral_of_le hb.2.le,integral_Ioc_eq_integral_Ioo]
    have sub : Ioo b (1:ℝ) ⊆ J := Ioo_subset_Ioo hb.1.le le_rfl
    have hc (t) (ht : t ∈ Ioo b (1:ℝ)) : ContinuousAt (fun s => z s*f s) t := by
      have h := sub ht
      exact (hc t h).mul ((Real.hasDerivAt_rpow_const (p:=q-1)
        (Or.inl h.1.ne')).continuousAt.mul ((hw.cont t h).sub
        (show ContinuousAt (line a m) t by unfold line; fun_prop)))
    have hle (t) (ht : t ∈ Ioo b (1:ℝ)) : z t * f t ≤ 0 := by
      have hwgt := Real.rpow_nonneg (sub ht).1.le (q-1)
      unfold f wt
      rcases lt_trichotomy t y with h|h|h
      · exact mul_nonpos_of_nonneg_of_nonpos (hp _ ⟨ht.1,h⟩)
          (mul_nonpos_of_nonneg_of_nonpos hwgt (sub_nonpos.mpr (hl _ ⟨ht.1,h⟩)))
      · rw [h,he,zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (hn _ ⟨h,ht.2⟩)
          (mul_nonneg hwgt (sub_nonneg.mpr (hr _ ⟨h,ht.2⟩)))
    constructor
    · apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hle t ht
    · intro hs
      refine strict_negative (hi.mono_measure (Measure.restrict_mono sub le_rfl)) hc hle
        ⟨hx.1,hx.2.trans hy.2⟩ ?_
      exact mul_neg_of_pos_of_neg hpx (mul_neg_of_pos_of_neg
        (Real.rpow_pos_of_pos (hb.1.trans hx.1) _) (sub_neg.mpr (hst hs x hx)))
  have hsum : (∫ t in (0:ℝ)..b, z t*f t) + (∫ t in b..(1:ℝ), z t*f t) =
      (∫ t in J, z t * wt q w t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (interval hi le_rfl hb.1.le hb.2.le)
      (interval hi hb.1.le hb.2.le le_rfl),intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have e : (fun t => z t*f t) = fun t => z t*wt q w t-z t*wt q (line a m) t := by
      ext t; simp only [f,wt,mul_sub]
    rw [e,integral_sub (mul_int hw.int hz) (mul_int (wt_int hq (line_nice a m)) hz),
      affine_cancel hq hz h₀ h₁,sub_zero]
  rw [← hsum]
  exact ⟨add_nonpos hleft hright.1, fun hs => add_neg_of_nonpos_of_neg hleft (hright.2 hs)⟩

end Planar.Compare
