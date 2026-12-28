import Chord

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare

variable {q b y : ℝ} {w z : ℝ → ℝ}

theorem mul_int {f : ℝ → ℝ} (hf : Integrable f unitM) (hz : Nice z) :
    Integrable (fun s => z s * f s) unitM := by
  obtain ⟨M,hM⟩ := hz.bdd
  apply (hf.norm.const_mul M).mono' (hz.meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)

theorem strict_negative {f : ℝ → ℝ} (hfi : Integrable f (volume.restrict (Ioo b y)))
    (hc : ∀ t ∈ Ioo b y, ContinuousAt f t)
    (hn : ∀ t ∈ Ioo b y, f t ≤ 0) {x : ℝ} (hx : x ∈ Ioo b y) (hp : f x < 0) :
    (∫ t in Ioo b y, f t) < 0 := by
  have h : 0 ≤ᵐ[volume.restrict (Ioo b y)] fun t => -f t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact neg_nonneg.mpr (hn t ht)
  have hle := integral_nonneg_of_ae h
  rw [integral_neg] at hle
  apply lt_of_le_of_ne (neg_nonneg.mp hle)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae h hfi.neg).mp
    (by simp only [integral_neg,he,neg_zero])
  have eq := Measure.eqOn_Ioo_of_ae_eq volume hz (fun t ht => (hc t ht).neg.continuousWithinAt)
    continuousOn_const hx
  exact (neg_pos.mpr hp).ne' eq

/-- On the first subinterval the prefix condition is paired with the
distribution function by Fubini. Endpoint atoms cause no boundary term. -/
theorem cdf_prefix {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hb : b ∈ J) {f : ℝ → ℝ}
    (hf : Integrable f unitM) (hz : ∫ s in (0:ℝ)..b, f s = 0)
    (hp : ∀ t ∈ Ioc (0:ℝ) b, 0 ≤ ∫ s in (0:ℝ)..t, f s) (p : ℝ) :
    (∫ t in (0:ℝ)..b, (cdfL μ t-p)*f t) ≤ 0 := by
  let m := volume.restrict (Ioc (0:ℝ) b)
  have hi : Integrable f m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
      (interval hf le_rfl hb.1.le hb.2.le)
  let g (x t : ℝ) := if t ≤ x then f t else 0
  have hg : Integrable (Function.uncurry g) (μ.prod m) := by
    have a : Integrable (fun z : ℝ × ℝ => f z.2) (μ.prod m) := by
      simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod hi
    have e : Function.uncurry g =
        ({z : ℝ × ℝ | z.2 ≤ z.1} : Set _).indicator (fun z => f z.2) := by
      ext z; simp only [Function.uncurry, g, Set.indicator, mem_setOf_eq]
    rw [e]
    exact a.indicator (measurableSet_le measurable_snd measurable_fst)
  have hnn : 0 ≤ ∫ t, ∫ x, g x t ∂μ ∂m := by
    rw [← integral_integral_swap hg]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    have e : g x = (Iic x).indicator f := by
      ext t; simp only [g, Set.indicator, mem_Iic]
    rw [e, show m = volume.restrict (Ioc (0:ℝ) b) from rfl,
      setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
    have h0 : 0 ≤ b ⊓ x := le_inf hb.1.le hx.1
    rw [← intervalIntegral.integral_of_le h0]
    rcases h0.eq_or_lt with h|h
    · rw [← h]; simp
    · exact hp _ ⟨h,inf_le_left⟩
  have e : (fun t => (cdfL μ t-p)*f t) =
      fun t => (1-p)*f t - ∫ x, g x t ∂μ := by
    ext t
    have hg' : (fun x => g x t) = (Ici t).indicator (fun _ => f t) := by
      ext x; simp only [g,Set.indicator,mem_Ici]
    rw [hg',integral_indicator_const _ measurableSet_Ici,smul_eq_mul,
      ← compl_Iio, measureReal_compl measurableSet_Iio,measureReal_univ_eq_one,cdfL]
    ring
  rw [e,intervalIntegral.integral_of_le hb.1.le,
    integral_sub (hi.const_mul _) (show Integrable (fun t => ∫ x, g x t ∂μ) m from
      hg.integral_prod_right),integral_const_mul,
    ← intervalIntegral.integral_of_le hb.1.le,hz,mul_zero]
  exact sub_nonpos.mpr hnn

theorem affine_cancel (hq : 0 < q) (hz : Nice z) (h0 : rho q z = 0)
    (h1 : piM q z = 0) (a m : ℝ) :
    (∫ t in J, z t * wt q (line a m) t) = 0 := by
  have e : (∫ t in J, z t * wt q (line a m) t) =
      (a/q)*rho q z + (m/(q+1))*piM q z := by
    rw [rho,piM,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hz.ir hq).const_mul _) ((hz.ip hq).const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hq1 : 0 < q+1 := by linarith
    have he : t^q = t^(q-1)*t := by rw [← Real.rpow_add_one ht.1.ne',sub_add_cancel]
    simp only [wt,line,he]
    field_simp
    ring
  rw [e,h0,h1]; ring

structure Pattern (q b : ℝ) (z : ℝ → ℝ) : Prop where
  nice : Nice z
  cont : ∀ t ∈ J, ContinuousAt z t
  zero : rho q z = 0
  first : piM q z = 0
  left : ∃ (μ : Measure ℝ) (p : ℝ), IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧ ∀ t ∈ Ioo (0:ℝ) b, z t = cdfL μ t - p
  crossing : ∃ y ∈ Ioo b 1, (∀ t ∈ Ioo b y, 0 ≤ z t) ∧ z y = 0 ∧
      (∀ t ∈ Ioo y 1, z t ≤ 0) ∧ ∃ t ∈ Ioo b y, 0 < z t

theorem prefix_strict (hq : 0 < q) (hb : b ∈ J) (hz : Pattern q b z)
    (hw : Curve q b w) : (∫ t in J, z t * wt q w t) < 0 := by
  obtain ⟨y,hy,hp,he,hn,x,hx,hpx⟩ := hz.crossing
  obtain ⟨a,m,h0,h1,hl,hm,hr⟩ := hw.barrier hq hb ⟨hb.1.trans hy.1,hy.2⟩ hy.1
  let f := wt q (fun t => w t - line a m t)
  have hf : Integrable f unitM := by
    have e : f = (wt q w) - (wt q (line a m)) := by
      ext t; simp only [f,wt,mul_sub,Pi.sub_apply]
    rw [e]
    exact hw.int.sub (wt_int hq (line_nice a m))
  have hi := mul_int hf hz.nice
  have hleft : (∫ t in (0:ℝ)..b, z t*f t) ≤ 0 := by
    obtain ⟨μ,p,hμ,hs,hz'⟩ := hz.left
    have hbp := Real.rpow_pos_of_pos hb.1 q
    have e : (∫ t in (0:ℝ)..b, f t) = 0 := by
      unfold avg at h1
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hbp.ne')).resolve_left hq.ne'
    have u (t) (ht : t ∈ Ioc (0:ℝ) b) : 0 ≤ ∫ s in (0:ℝ)..t, f s := by
      have h := (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 q)).mp (h0 t ht)
      rw [zero_mul] at h
      exact nonneg_of_mul_nonneg_right h hq
    have l := cdf_prefix hs hb hf e u p
    rw [intervalIntegral.integral_of_le hb.1.le,integral_Ioc_eq_integral_Ioo] at l ⊢
    apply le_trans (le_of_eq _) l
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht; dsimp only; rw [hz' t ht]
  have hright : (∫ t in b..(1:ℝ), z t*f t) < 0 := by
    rw [intervalIntegral.integral_of_le hb.2.le,integral_Ioc_eq_integral_Ioo]
    have sub : Ioo b (1:ℝ) ⊆ J := Ioo_subset_Ioo hb.1.le le_rfl
    have hc (t) (ht : t ∈ Ioo b (1:ℝ)) : ContinuousAt (fun s => z s*f s) t := by
      have h := sub ht
      exact (hz.cont t h).mul ((Real.hasDerivAt_rpow_const (p:=q-1)
        (Or.inl h.1.ne')).continuousAt.mul ((hw.cont t h).sub
        (show ContinuousAt (line a m) t by unfold line; fun_prop)))
    have hle (t) (ht : t ∈ Ioo b (1:ℝ)) : z t * f t ≤ 0 := by
      have hwgt := Real.rpow_nonneg (sub ht).1.le (q-1)
      unfold f wt
      rcases lt_trichotomy t y with h|h|h
      · exact mul_nonpos_of_nonneg_of_nonpos (hp _ ⟨ht.1,h⟩)
          (mul_nonpos_of_nonneg_of_nonpos hwgt (sub_nonpos.mpr (hl _ ⟨ht.1,h⟩).le))
      · rw [h,he,zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (hn _ ⟨h,ht.2⟩)
          (mul_nonneg hwgt (sub_nonneg.mpr (hr _ ⟨h,ht.2⟩).le))
    refine strict_negative (hi.mono_measure (Measure.restrict_mono sub le_rfl)) hc hle
      ⟨hx.1,hx.2.trans hy.2⟩ ?_
    exact mul_neg_of_pos_of_neg hpx (mul_neg_of_pos_of_neg
      (Real.rpow_pos_of_pos (hb.1.trans hx.1) _) (sub_neg.mpr (hl x hx)))
  have hsum := add_neg_of_nonpos_of_neg hleft hright
  rw [intervalIntegral.integral_add_adjacent_intervals (interval hi le_rfl hb.1.le hb.2.le)
      (interval hi hb.1.le hb.2.le le_rfl),intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] at hsum
  have e : (fun t => z t*f t) = fun t => z t*wt q w t-z t*wt q (line a m) t := by
    ext t; simp only [f,wt,mul_sub]
  rw [e,integral_sub (mul_int hw.int hz.nice) (mul_int (wt_int hq (line_nice a m)) hz.nice),
    affine_cancel hq hz.nice hz.zero hz.first,sub_zero] at hsum
  exact hsum

end Planar.Compare
