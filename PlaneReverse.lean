import PlaneLaw
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Planar.Geometry

/-! # Recovering the shape of a planar density

The support is not assumed bounded. A half-sized copy of the positive
set sits in a superlevel set of finite measure. Next choose a compact
subset carrying over four fifths of that area. Every half-sized copy of
this subset centered at a point of the positive set must intersect the
subset, giving a common compact bound on the possible centers. -/

variable {s : ℝ} {f : Plane → ℝ}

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
    rw [Real.rpow_inv_rpow (by positivity) hs.ne']
    linarith only [h₁, Real.rpow_nonneg (h.nonneg x) s]
  have hfin := lt_of_le_of_lt (measure_mono he) (h.integrable.measure_ge_lt_top hc)
  rw [dilate, hom_eq, Measure.addHaar_image_homothety] at hfin
  by_contra hn
  exact hfin.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨by positivity, top_unique (not_lt.mp hn)⟩))

theorem SDensity.area_pos (h : SDensity s f) (hs : 0 < s) :
    0 < area (positive f) :=
  ENNReal.toReal_pos h.support_pos.ne' (h.support_finite hs).ne

private lemma compact_core {A : Set Plane} (hm : MeasurableSet A)
    (hp : 0 < area A) (hf : volume A < ∞) :
    ∃ K ⊆ A, IsCompact K ∧ area A < 5/4 * area K := by
  have hε : 0 < area A / 5 := by positivity
  obtain ⟨K, hK, hc, h⟩ := hm.exists_isCompact_lt_add hf.ne
    (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hK, hc, ?_⟩
  have h' := (ENNReal.toReal_lt_toReal hf.ne
    (ENNReal.add_ne_top.mpr ⟨hc.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩)).mpr h
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h'
  change area A < area K + area A / 5 at h'
  linarith

theorem SDensity.compact (h : SDensity s f) (hs : 0 < s) :
    IsCompact (closure (positive f)) := by
  obtain ⟨K,hK,hc,harea⟩ := compact_core
    (measurableSet_lt measurable_const h.usc.measurable) (h.area_pos hs) (h.support_finite hs)
  change area (positive f) < 5/4 * area K at harea
  let T : Plane × Plane → Plane := fun p => (2:ℝ) • p.1 - p.2
  have hT : Continuous T := by unfold T; fun_prop
  apply ((hc.prod hc).image hT).closure_of_subset
  intro x hx
  have hd := dilate_compact hc x (1/2)
  have hi : ¬ Disjoint K (dilate K x (1/2)) := by
    intro hdis
    have hsub : K ∪ dilate K x (1/2) ⊆ positive f := by
      refine union_subset hK ?_
      rintro _ ⟨y,hy,rfl⟩
      exact hom_mem h.concave.1 hx ⟨by norm_num, by norm_num⟩ (hK hy)
    have hle := measureReal_mono hsub (h.support_finite hs).ne
    rw [measureReal_union hdis hd.measurableSet hc.measure_lt_top.ne hd.measure_lt_top.ne] at hle
    change area K + area (dilate K x (1/2)) ≤ area (positive f) at hle
    rw [area_dilate] at hle
    linarith
  obtain ⟨y, hy, z, hz, he⟩ := not_disjoint_iff.mp hi
  refine ⟨(y,z), ⟨hy,hz⟩, ?_⟩
  rw [← he]
  ext <;> simp [T, hom] <;> ring

theorem SDensity.peak (h : SDensity s f) (hs : 0 < s) :
    ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h.support_pos.ne'
  have hx₀ : 0 < f x := hx
  by_contra hn
  have hcover : closure (positive f) ⊆ ⋃ y : Plane, f ⁻¹' Iio (f y) := by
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

def peakValue (f : Plane → ℝ) := sSup (range f)

def toShape (s : ℝ) (f : Plane → ℝ) (x : Plane) :=
  (f x)^s / (peakValue f)^s

theorem peakValue_eq {z : Plane} (hm : ∀ x, f x ≤ f z) : peakValue f = f z :=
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
  · rw [h.toShape_support hs, ← area_closure h.concave.1]
    exact h.area_pos hs

theorem SDensity.toShape_pow (h : SDensity s f) (hs : 0 < s) (x : Plane) :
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

theorem Shape.peak_fromShape (h : Shape g) (hs : 0 < s) :
    peakValue (fromShape s g) = 1 / normalizer s g := by
  obtain ⟨z,hz⟩ := h.peak
  have hm (x : Plane) : fromShape s g x ≤ fromShape s g z := by
    rw [fromShape, fromShape, hz, Real.one_rpow]
    exact div_le_div_of_nonneg_right (Real.rpow_le_one (h.nonneg x) (h.upper x)
      (one_div_pos.mpr hs).le) (h.normalizer_pos hs).le
  rw [peakValue_eq hm, fromShape, hz, Real.one_rpow]

theorem Shape.to_from (h : Shape g) (hs : 0 < s) :
    toShape s (fromShape s g) = g := by
  have hz := h.normalizer_pos hs
  ext x
  rw [toShape, h.peak_fromShape hs, fromShape, Real.div_rpow
    (Real.rpow_nonneg (h.nonneg x) _) hz.le, Real.div_rpow zero_le_one hz.le,
    one_div, Real.rpow_inv_rpow (h.nonneg x) hs.ne', Real.one_rpow]
  have hp := Real.rpow_pos_of_pos hz s
  field_simp

theorem density_iff_shape (hs : 0 < s) :
    SDensity s f ↔ ∃ g, Shape g ∧ fromShape s g = f := by
  constructor
  · exact fun h => ⟨toShape s f, h.toShape_spec hs, h.from_to hs⟩
  · rintro ⟨g,h,rfl⟩
    exact h.fromShape_density hs

end Planar.Geometry
