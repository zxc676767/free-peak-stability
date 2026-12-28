import RealLineBody
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Planar.RealLine

/-! # Uniform height law on the positive set of a one-dimensional shape

The law here is the actual push-forward of normalized Lebesgue measure
and uses no artificial values at zero outside the positive set. -/

def uniformPositive (g : ℝ → ℝ) : Measure ℝ :=
  (volume (positive g))⁻¹ • (volume.restrict (positive g))

def heightLaw (g : ℝ → ℝ) : Measure ℝ := (uniformPositive g).map g

variable {g f : ℝ → ℝ} {t q s α : ℝ}

theorem Shape.positive_meas (h : Shape g) : MeasurableSet (positive g) :=
  measurableSet_lt measurable_const h.usc.measurable

theorem Shape.volume_positive (h : Shape g) :
    0 < volume (positive g) ∧ volume (positive g) < ∞ := by
  apply ENNReal.toReal_pos_iff.mp
  exact (show 0 < length (positive g) by rw [h.length_positive]; exact h.pos)

theorem Shape.uniform_prob (h : Shape g) : IsProbabilityMeasure (uniformPositive g) := by
  constructor
  rw [uniformPositive, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h.volume_positive.1.ne' h.volume_positive.2.ne]

theorem Shape.height_prob (h : Shape g) : IsProbabilityMeasure (heightLaw g) := by
  letI := h.uniform_prob
  exact isProbabilityMeasure_map h.usc.measurable.aemeasurable

theorem Shape.height_support (h : Shape g) :
    ∀ᵐ t ∂heightLaw g, t ∈ Ioc (0:ℝ) 1 := by
  rw [heightLaw, ae_map_iff h.usc.measurable.aemeasurable
    (show MeasurableSet {t | t ∈ Ioc (0:ℝ) 1} from measurableSet_Ioc)]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem h.positive_meas] with x hx
  exact ⟨hx, h.upper x⟩

theorem Shape.height_tail (h : Shape g) (ht : 0 < t) :
    (heightLaw g).real (Ici t) = radius g t := by
  rw [radius,if_neg ht.ne', ← h.length_positive, heightLaw,
    map_measureReal_apply h.usc.measurable measurableSet_Ici]
  change (uniformPositive g).real (level g t) = _
  rw [uniformPositive, Measure.real, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' h.positive_meas, inter_eq_left.mpr (level_sub g ht),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

theorem Shape.height_integral (h : Shape g) {k : ℝ → ℝ} (hk : Measurable k) :
    (∫ u, k u ∂heightLaw g) =
      (∫ x in positive g, k (g x)) / length (positive g) := by
  rw [heightLaw, integral_map h.usc.measurable.aemeasurable hk.aestronglyMeasurable,
    uniformPositive, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  rfl

theorem Shape.P_eq (h : Shape g) (q : ℝ) :
    Line.P (heightLaw g) q =
      q * ((∫ x in positive g, (g x)^(q-1)) / length (positive g)) := by
  rw [Line.P, h.height_integral (k := fun x => x^(q-1)) (measurable_id.pow_const (q-1))]

/-- The class of one-dimensional upper semicontinuous s-concave probability densities.
Compactness of the support and existence of a peak are consequences. -/
structure SDensity (s : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : (∫ x, f x) = 1
  usc : UpperSemicontinuous f
  concave : ConcaveOn ℝ (positive f) (fun x => (f x)^s)

def normalizer (s : ℝ) (g : ℝ → ℝ) := ∫ x, (g x)^(1/s)
def fromShape (s : ℝ) (g : ℝ → ℝ) (x : ℝ) := (g x)^(1/s) / normalizer s g

theorem usc_pow_div (hf : UpperSemicontinuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    UpperSemicontinuous (fun x => (f x)^r / c) := by
  intro x y hy
  have hc₁ : Continuous (fun t : ℝ => t^r / c) :=
    (continuous_id'.rpow_const (fun _ => Or.inr hr.le)).div_const _
  have hgt : ∀ᶠ z in 𝓝[>] (f x), f x < z := self_mem_nhdsWithin
  obtain ⟨z, hz, hz'⟩ := (hgt.and
    ((hc₁.continuousAt.eventually_lt (continuousAt_const (y := y)) hy).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [hf x z hz] with w hw
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hf₀ w) hw.le hr.le) hc.le) hz'

theorem SDensity.support_pos (h : SDensity s f) : 0 < volume (positive f) := by
  have h1 : 0 < ∫ x, f x := by rw [h.mass]; norm_num
  have hs := (integral_pos_iff_support_of_nonneg h.nonneg h.integrable).mp h1
  apply hs.trans_le
  apply measure_mono
  exact fun x hx => lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)

theorem SDensity.support_finite (h : SDensity s f) (hs : 0 < s) :
    volume (positive f) < ∞ := by
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  have hz₀ : 0 < f z := hz
  let c := ((f z)^s/2)^(s⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have he : dilate (positive f) z (1/2) ⊆ {x | c ≤ f x} := by
    rintro _ ⟨x,hx,rfl⟩
    apply (Real.rpow_le_rpow_iff hc.le (h.nonneg _) hs).mp
    have h₁ := h.concave.2 hx hz (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1-1/2 by norm_num) (by ring)
    simp only [smul_eq_mul] at h₁
    unfold c hom
    simp only [smul_eq_mul]
    rw [Real.rpow_inv_rpow (by positivity) hs.ne']
    linarith only [h₁, Real.rpow_nonneg (h.nonneg x) s]
  have hfin := lt_of_le_of_lt (measure_mono he) (h.integrable.measure_ge_lt_top hc)
  rw [dilate, hom_eq, Measure.addHaar_image_homothety] at hfin
  apply lt_top_iff_ne_top.mpr
  intro heq
  exact hfin.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨by positivity, heq⟩))

theorem SDensity.length_pos (h : SDensity s f) (hs : 0 < s) :
    0 < length (positive f) :=
  ENNReal.toReal_pos h.support_pos.ne' (h.support_finite hs).ne

theorem SDensity.compact (h : SDensity s f) (hs : 0 < s) :
    IsCompact (closure (positive f)) := by
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  apply (isCompact_Icc (a := z-length (positive f)) (b := z+length (positive f))).closure_of_subset
  intro x hx
  have hle (u v : ℝ) (hu : u ∈ positive f) (hv : v ∈ positive f) :
      v-u ≤ length (positive f) := by
    have hm := measureReal_mono (μ:=volume) (h.concave.1.ordConnected.out hu hv)
      (h.support_finite hs).ne
    rw [Real.volume_real_Icc] at hm
    exact (le_max_left _ _).trans hm
  exact ⟨by linarith only [hle _ _ hx hz],by linarith only [hle _ _ hz hx]⟩

theorem SDensity.peak (h : SDensity s f) (hs : 0 < s) :
    ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  have hx₀ : 0 < f x := hx
  by_contra hn
  have hcover : closure (positive f) ⊆ ⋃ y : ℝ, f ⁻¹' Iio (f y) := by
    intro z _
    by_contra hbad
    have hm : ∀ y, f y ≤ f z := fun y => not_lt.mp fun hy =>
      hbad (mem_iUnion.mpr ⟨y,hy⟩)
    exact hn ⟨z,hx₀.trans_le (hm x),hm⟩
  obtain ⟨S,hS⟩ := (h.compact hs).elim_finite_subcover
    (fun y => f ⁻¹' Iio (f y)) (fun y => h.usc.isOpen_preimage _) hcover
  obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hS (subset_closure hx))
  obtain ⟨z,hz,hm⟩ := S.exists_max_image f ⟨y,hy⟩
  have hzx : f x ≤ f z := by
    obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS (subset_closure hx))
    exact (show f x < f w from he).le.trans (hm w hw)
  have hz' : z ∈ positive f := hx₀.trans_le hzx
  obtain ⟨w,hw,he⟩ := mem_iUnion₂.mp (hS (subset_closure hz'))
  exact not_lt.mpr (hm w hw) he

def peakValue (f : ℝ → ℝ) := sSup (range f)

def toShape (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (f x)^s / (peakValue f)^s

theorem peakValue_eq {z : ℝ} (hm : ∀ x, f x ≤ f z) : peakValue f = f z :=
  IsGreatest.csSup_eq ⟨mem_range_self z, by rintro _ ⟨x,rfl⟩; exact hm x⟩

theorem SDensity.peak_pos (h : SDensity s f) (hs : 0 < s) : 0 < peakValue f := by
  obtain ⟨z,hz,hm⟩ := h.peak hs
  rwa [peakValue_eq hm]

theorem SDensity.toShape_support (h : SDensity s f) (hs : 0 < s) :
    positive (toShape s f) = positive f := by
  ext x
  change 0 < (f x)^s / (peakValue f)^s ↔ 0 < f x
  constructor
  · intro hp
    by_contra hx
    rw [le_antisymm (not_lt.mp hx) (h.nonneg x), Real.zero_rpow hs.ne', zero_div] at hp
    exact (lt_irrefl _ hp)
  · exact fun hx => div_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (h.peak_pos hs) _)

theorem SDensity.toShape_spec (h : SDensity s f) (hs : 0 < s) : Shape (toShape s f) := by
  obtain ⟨z,hz,hm⟩ := h.peak hs
  have hp := Real.rpow_pos_of_pos (h.peak_pos hs) s
  refine ⟨fun x => div_nonneg (Real.rpow_nonneg (h.nonneg x) _) hp.le, ?_, ⟨z,?_⟩,
    usc_pow_div h.usc h.nonneg hs hp, ?_, ?_, ?_⟩
  · intro x
    apply (div_le_one hp).mpr
    rw [peakValue_eq hm]
    exact Real.rpow_le_rpow (h.nonneg x) (hm x) hs.le
  · rw [toShape, ← peakValue_eq hm, div_self hp.ne']
  · rw [h.toShape_support hs]
    refine ⟨h.concave.1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, toShape, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (h.concave.2 hx hy ha hb hab) hp.le
  · rw [h.toShape_support hs]; exact h.compact hs
  · rw [h.toShape_support hs, ← length_closure h.concave.1]
    exact h.length_pos hs

theorem SDensity.toShape_pow (h : SDensity s f) (hs : 0 < s) (x : ℝ) :
    (toShape s f x)^(1/s) = f x / peakValue f := by
  rw [toShape, Real.div_rpow (Real.rpow_nonneg (h.nonneg x) _)
    (Real.rpow_nonneg (h.peak_pos hs).le _), one_div, Real.rpow_rpow_inv (h.nonneg x) hs.ne',
    Real.rpow_rpow_inv (h.peak_pos hs).le hs.ne']

theorem SDensity.toShape_normalizer (h : SDensity s f) (hs : 0 < s) :
    normalizer s (toShape s f) = 1 / peakValue f := by
  simp_rw [normalizer, h.toShape_pow hs]
  rw [integral_div, h.mass]

theorem SDensity.from_to (h : SDensity s f) (hs : 0 < s) :
    fromShape s (toShape s f) = f := by
  ext x
  rw [fromShape, h.toShape_pow hs, h.toShape_normalizer hs]
  have hp := h.peak_pos hs
  field_simp

end Planar.RealLine
