import Layer

/-! Independent proof of the elementary bound on the unit interval.
The two coordinates of the product space are ordered only for the pointwise
comparison. Factorization is applied to the original, unsorted coordinates. -/

noncomputable section
open MeasureTheory Set
namespace Planar

theorem one_sub_rpow_lower {x q : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hq' : q ≤ 1) : q * (1 - x) ≤ 1 - x ^ q := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Ioc x 1) :=
    integrableOn_Ioc_iff_integrableOn_Ioo.mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (zero_lt_one : (0:ℝ)<1)).mpr
        (by linarith : -1 < q - 1)).mono_set (Ioo_subset_Ioo_left hx.1))
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc x 1) := by
    exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have h : (∫ t in Ioc x (1:ℝ), (1:ℝ)) ≤ ∫ t in Ioc x 1, t ^ (q-1) := by
    refine setIntegral_mono_on hc hi measurableSet_Ioc ?_
    intro t ht
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hx.1.trans_lt ht.1)
      ht.2 (sub_nonpos.mpr hq')
  rw [← intervalIntegral.integral_of_le hx.2, ← intervalIntegral.integral_of_le hx.2,
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    integral_rpow (Or.inl (by linarith : -1 < q-1)), sub_add_cancel, Real.one_rpow] at h
  rw [mul_comm]
  exact (le_div_iff₀ hq).mp h

theorem sorted_legacy {a b q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) (hq : 0 < q) (hq' : q ≤ 1) :
    (1+q) * ((a^q*(1-a)) * (b^q*(1-b))) ≤
      a^q*(1-a) + b^q*(1-b) + (min a b)^(q+1) - a^q*b^q := by
  rw [min_eq_left hab, Real.rpow_add_one' ha.1 (by linarith : q+1 ≠ 0)]
  have h0 := Real.rpow_nonneg ha.1 q
  have h1 := Real.rpow_le_one hb.1 hb.2 hq.le
  have h2 := Real.rpow_le_rpow ha.1 hab hq.le
  calc
    _ ≤ (1+q)*(a^q * (1-b)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact mul_le_mul (mul_le_of_le_one_right h0 (sub_le_self _ ha.1))
        (mul_le_of_le_one_left (sub_nonneg.mpr hb.2) h1)
        (mul_nonneg (Real.rpow_nonneg hb.1 _) (sub_nonneg.mpr hb.2)) h0
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hb.2),
        mul_le_mul_of_nonneg_left (one_sub_rpow_lower hb hq hq') h0]

theorem pair_legacy {a b q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hq' : q ≤ 1) :
    (1+q) * ((a^q*(1-a)) * (b^q*(1-b))) ≤
      a^q*(1-a) + b^q*(1-b) + (min a b)^(q+1) - a^q*b^q := by
  rcases le_total a b with h|h
  · exact sorted_legacy ha hb h hq hq'
  · have h' := sorted_legacy hb ha h hq hq'
    rw [min_comm b a] at h'
    linarith only [h']

section Moments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}

theorem prod_support (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ.prod μ, z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  exact ⟨hx,hy⟩

theorem momR_integrable (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun x : ℝ => x ^ q) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (measurable_id.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 q)]
  exact Real.rpow_le_one hx.1 hx.2 hq.le

theorem momR_mem (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    momR μ q ∈ Icc (0:ℝ) 1 := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    exact Real.rpow_nonneg hx.1 _
  · have h : momR μ q ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
      refine integral_mono_ae (momR_integrable hs hq) (integrable_const _) ?_
      filter_upwards [hs] with x hx
      exact Real.rpow_le_one hx.1 hx.2 hq.le
    simpa using h

theorem minPow_integrable (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun z : ℝ × ℝ => min z.1 z.2 ^ q) (μ.prod μ) := by
  refine (integrable_const (μ := μ.prod μ) (1 : ℝ)).mono'
    ((measurable_fst.min measurable_snd).pow_const q).aestronglyMeasurable ?_
  filter_upwards [prod_support hs] with z hz
  have h0 := le_min hz.1.1 hz.2.1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 q)]
  exact Real.rpow_le_one h0 ((min_le_left _ _).trans hz.1.2) hq.le

theorem minPow_bound_of_le {p : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hp : 2*q ≤ p) :
    (∫ x : ℝ × ℝ, min x.1 x.2 ^ p ∂(μ.prod μ)) ≤ momR μ q ^ 2 := by
  have hg := momR_integrable hs hq
  rw [momR, sq, ← integral_prod_mul]
  refine integral_mono_ae (minPow_integrable hs (by linarith : 0 < p)) (hg.mul_prod hg) ?_
  filter_upwards [prod_support hs] with z hz
  have h0 := le_min hz.1.1 hz.2.1
  have h1 := (min_le_left z.1 z.2).trans hz.1.2
  calc
    min z.1 z.2 ^ p ≤ min z.1 z.2 ^ (q+q) :=
      Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by linarith) (by linarith)
    _ = min z.1 z.2 ^ q * min z.1 z.2 ^ q :=
      Real.rpow_add' h0 (by linarith : q+q ≠ 0)
    _ ≤ z.1 ^ q * z.2 ^ q :=
      mul_le_mul (Real.rpow_le_rpow h0 (min_le_left _ _) hq.le)
        (Real.rpow_le_rpow h0 (min_le_right _ _) hq.le)
        (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hz.1.1 _)

theorem minPow_bound (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    (∫ x : ℝ × ℝ, min x.1 x.2 ^ (2*q) ∂(μ.prod μ)) ≤ momR μ q ^ 2 :=
  minPow_bound_of_le hs hq le_rfl

theorem minMoment_bound (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1) :
    minMoment μ q ≤ momR μ q ^ 2 :=
  minPow_bound_of_le hs hq (by linarith : 2*q ≤ q+1)

end Moments

theorem legacy_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hq' : q ≤ 1) :
    (1+q) * (momH μ q)^2 ≤ momW μ q := by
  let f := fun x : ℝ => x ^ q * (1-x)
  let g := fun x : ℝ => x ^ q
  let m := fun z : ℝ × ℝ => min z.1 z.2 ^ (q+1)
  have hs2 := prod_support hs
  have hf : Integrable f μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      ((measurable_id.pow_const q).mul (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hx.1 q) (sub_nonneg.mpr hx.2))]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hx.1 q)
      (sub_le_self _ hx.1)).trans (Real.rpow_le_one hx.1 hx.2 hq.le)
  have hg : Integrable g μ := momR_integrable hs hq
  have hm : Integrable m (μ.prod μ) := minPow_integrable hs (by linarith)
  have h1 : Integrable (fun z : ℝ × ℝ => f z.1) (μ.prod μ) := by
    simpa only [mul_one] using hf.mul_prod (integrable_const (μ := μ) (1:ℝ))
  have h2 : Integrable (fun z : ℝ × ℝ => f z.2) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod hf
  have h12 : Integrable (fun z : ℝ × ℝ => f z.1 + f z.2) (μ.prod μ) := h1.add h2
  have h123 : Integrable (fun z : ℝ × ℝ => f z.1 + f z.2 + m z) (μ.prod μ) := h12.add hm
  have e1 : (∫ z : ℝ × ℝ, f z.1 ∂μ.prod μ) = ∫ x, f x ∂μ := by
    simpa using integral_prod_mul (μ:=μ) (ν:=μ) f (fun _ => (1:ℝ))
  have e2 : (∫ z : ℝ × ℝ, f z.2 ∂μ.prod μ) = ∫ x, f x ∂μ := by
    simpa using integral_prod_mul (μ:=μ) (ν:=μ) (fun _ => (1:ℝ)) f
  have h : (∫ z : ℝ × ℝ, (1+q) * (f z.1 * f z.2) ∂μ.prod μ) ≤
      (∫ z : ℝ × ℝ, f z.1 + f z.2 + m z - g z.1 * g z.2 ∂μ.prod μ) := by
    refine integral_mono_ae ((hf.mul_prod hf).const_mul (1+q)) (h123.sub (hg.mul_prod hg)) ?_
    filter_upwards [hs2] with z hz
    exact pair_legacy hz.1 hz.2 hq hq'
  rw [integral_const_mul, integral_prod_mul, integral_sub h123 (hg.mul_prod hg),
    integral_add h12 hm, integral_add h1 h2, e1, e2, integral_prod_mul] at h
  rw [momW, two_mul, sq, sq]
  exact h

end Planar
