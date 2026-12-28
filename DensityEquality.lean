import DensityOptimum
import PlaneGauges

/-! Equality for upper semicontinuous probability densities in the plane.
The normalizer in fromShape is the full integral, so each formula fixes
the value of the density at every point, even on the boundary. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Geometry
open Delta

variable {s q r u c : ℝ} {f g : Plane → ℝ} {K : Set Plane}

/-- A normalized constant profile gives the uniform probability density. -/
theorem uniform_normalized (hk : Body K) (hs : 0 < s) :
    fromShape s (K.indicator (fun _ => (1:ℝ))) = K.indicator (fun _ => 1 / area K) := by
  have pow (x : Plane) : (K.indicator (fun _ => (1:ℝ)) x)^(1/s) =
      K.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,Real.one_rpow]
    · rw [indicator_of_not_mem hx,Real.zero_rpow (one_div_pos.mpr hs).ne']
  have he : normalizer s (K.indicator (fun _ => (1:ℝ))) = area K := by
    simp_rw [normalizer,pow]
    rw [integral_indicator_const _ hk.compact.measurableSet,smul_eq_mul,mul_one]
    rfl
  ext x
  rw [fromShape,he,pow]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,zero_div]

theorem SDensity.core (h : SDensity s f) (hs : 0 < s) : Body (closure (positive f)) := by
  rw [← h.toShape_support hs]
  exact (h.toShape_spec hs).body

theorem SDensity.model_iff (h : SDensity s f) (hs : 0 < s) (hg : Shape g) :
    toShape s f = g ↔ f = fromShape s g := by
  constructor
  · intro he
    rw [← he,h.from_to hs]
  · intro he
    rw [he,hg.to_from hs]

theorem SDensity.cone_iff (h : SDensity s f) (hs : 0 < s) (hr : r ∈ Ico (0:ℝ) 1) :
    (∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = 1-(1-r)*t) ↔
      ∃! z, z ∈ closure (positive f) ∧
        f = fromShape s (gaugeCone (closure (positive f)) z r) := by
  rw [densityRadius,(h.toShape_spec hs).cone_iff hr,h.toShape_support hs]
  apply existsUnique_congr
  intro z
  exact and_congr_right fun hz => h.model_iff hs (gaugeCone_shape (h.core hs) hz hr).1

theorem SDensity.gauge_iff (h : SDensity s f) (hs : 0 < s) (hu : u ∈ Ico (0:ℝ) 1)
    (hc : 0 < c) (hb : c*(1-u) ≤ 1) :
    (∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = bent u c t) ↔
      ∃! z, z ∈ closure (positive f) ∧
        f = fromShape s (gaugeHeight (closure (positive f)) z u c) := by
  simp only [densityRadius,bent,(h.toShape_spec hs).gauge_iff hu hc hb,h.toShape_support hs]
  apply existsUnique_congr
  intro z
  exact and_congr_right fun hz => h.model_iff hs (gaugeHeight_shape (h.core hs) hz hu hc hb).1

theorem SDensity.uniform_iff (h : SDensity s f) (hs : 0 < s) :
    (∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = 1) ↔
      f = (closure (positive f)).indicator (fun _ => 1/area (closure (positive f))) := by
  rw [densityRadius,(h.toShape_spec hs).uniform_iff,h.toShape_support hs,
    h.model_iff hs (uniform_shape (h.core hs)).1,uniform_normalized (h.core hs) hs]

private theorem affine_mass {D : ℝ → ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-r)*t) (hq : 0 < q) : mStar D q = r := by
  letI := endpoint_prob hr
  rw [mStar_eq (endpoint_support r) (fun t ht => by
    rw [he t ht,endpoint_cdf hr t ht,mul_comm t]) hq,(endpoint_eq hr hq).1]

theorem SDensity.sharp_radius (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1) :
    sharpR q (mStar (densityRadius s f) q) ≤ detAt (densityP s f) q ∧
    (detAt (densityP s f) q = sharpR q (mStar (densityRadius s f) q) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = 1-(1-mStar (densityRadius s f) q)*t) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  exact ((hg.profile_of_radius hg.radius_spec).sharp hq hu)

theorem SDensity.sharp_fixed (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) :
    (mStar (densityRadius s f) q = r ∧ detAt (densityP s f) q = sharpR q r) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = 1-(1-r)*t := by
  have hiff := (h.sharp_radius hs hq hu).2
  constructor
  · rintro ⟨hm,hd⟩
    rw [hm] at hiff
    exact hiff.mp hd
  · intro he
    have hm := affine_mass hr he hq
    rw [hm] at hiff
    exact ⟨hm,hiff.mpr he⟩

/-- All nonuniform equality densities in (8.5), with the unique center. -/
theorem SDensity.equality85 (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (hr : r ∈ Ico (0:ℝ) 1) :
    (mStar (densityRadius s f) q = r ∧ detAt (densityP s f) q = sharpR q r) ↔
      ∃! z, z ∈ closure (positive f) ∧
        f = fromShape s (gaugeCone (closure (positive f)) z r) :=
  (h.sharp_fixed hs hq hu ⟨hr.1,hr.2.le⟩).trans (h.cone_iff hs hr)

/-- The remaining equality densities in (8.5) are uniform. -/
theorem SDensity.equality85_uniform (h : SDensity s f) (hs : 0 < s)
    (hq : 0 < q) (hu : q ≤ 1) :
    (mStar (densityRadius s f) q = 1 ∧ detAt (densityP s f) q = sharpR q 1) ↔
      f = (closure (positive f)).indicator (fun _ => 1/area (closure (positive f))) := by
  rw [h.sharp_fixed hs hq hu (right_mem_Icc.mpr zero_le_one),← h.uniform_iff hs]
  simp

/-- Equality at a single admissible exponent fixes all positive moments
and the determinant with the original density kept fixed. -/
theorem SDensity.propagate85 (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1)
    (he : detAt (densityP s f) q = sharpR q (mStar (densityRadius s f) q)) :
    ∀ v : ℝ, 0 < v →
      mStar (densityRadius s f) v = mStar (densityRadius s f) q ∧
      densityP s f v = U v (mStar (densityRadius s f) q) ∧
      detAt (densityP s f) v = sharpR v (mStar (densityRadius s f) q) := by
  have hg := h.toShape_spec hs
  letI := hg.height_prob
  exact (hg.profile_of_radius hg.radius_spec).all_exponents hq hu he

theorem SDensity.mStar_mem (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) :
    mStar (densityRadius s f) q ∈ Icc (0:ℝ) 1 := by
  obtain ⟨μ,hμ,hm,he⟩ := (h.toShape_spec hs).radius_spec.law
  rw [densityRadius,mStar_eq hm he hq]
  exact momR_mem hm hq

/-- Affine branch of the planar equality classification. -/
def AffineDensity (s : ℝ) (f : Plane → ℝ) (r : ℝ) : Prop :=
  (r = 1 ∧ f = (closure (positive f)).indicator (fun _ => 1/area (closure (positive f)))) ∨
  (r ∈ Ico (0:ℝ) 1 ∧ ∃! z, z ∈ closure (positive f) ∧
    f = fromShape s (gaugeCone (closure (positive f)) z r))

theorem SDensity.affine_iff (h : SDensity s f) (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    (∀ t ∈ Ioo (0:ℝ) 1, densityRadius s f t = 1-(1-r)*t) ↔ AffineDensity s f r := by
  rcases hr.2.eq_or_lt with hr1|hr1
  · subst r
    simpa [AffineDensity] using h.uniform_iff hs
  · have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1,hr1⟩
    simpa only [AffineDensity,hr1.ne,hr',false_and,true_and,false_or] using h.cone_iff hs hr'

theorem SDensity.bound86 (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) :
    sharpC q * radiusH (densityRadius s f) q ^ 2 ≤ radiusW (densityRadius s f) q :=
  (h.toShape_spec hs).radius_spec.aux hq

theorem bent_H_pos {D : ℝ → ℝ} (hq : 0 < q) (hc : 0 < c) (hb : c*(1-xi q) ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = bent (xi q) c t) : 0 < radiusH D q := by
  rw [radiusH,mStar_congr he q,mStar_congr he (q+1)]
  exact (bent_attains hq hc hb).2.1

/-- Both branches of (8.6) in terms of pointwise density formulas. In the
positive-H branch the knot is fixed by q and the center is unique. -/
theorem SDensity.equality86 (h : SDensity s f) (hs : 0 < s) (hq : 0 < q) :
    radiusW (densityRadius s f) q = sharpC q * radiusH (densityRadius s f) q ^ 2 ↔
      (radiusH (densityRadius s f) q = 0 ∧
        AffineDensity s f (mStar (densityRadius s f) q)) ∨
      (0 < radiusH (densityRadius s f) q ∧
        ∃ c : ℝ, 0 < c ∧ c*(1-xi q) ≤ 1 ∧ ∃! z, z ∈ closure (positive f) ∧
          f = fromShape s (gaugeHeight (closure (positive f)) z (xi q) c)) := by
  have hr := h.mStar_mem hs hq
  have hi := xi_mem hq
  have hi' : xi q ∈ Ico (0:ℝ) 1 := ⟨hi.1.le,hi.2⟩
  have hd : Radius (densityRadius s f) := (h.toShape_spec hs).radius_spec
  rw [hd.equality hq]
  constructor
  · rintro (he|⟨c,hc,hb,he⟩)
    · refine Or.inl ⟨?_,(h.affine_iff hs hr).mp he⟩
      rw [radiusH,affine_mass hr he (show 0 < q+1 by linarith),sub_self]
    · exact Or.inr ⟨bent_H_pos hq hc hb he,c,hc,hb,(h.gauge_iff hs hi' hc hb).mp he⟩
  · rintro (⟨_,he⟩|⟨_,c,hc,hb,he⟩)
    · exact Or.inl ((h.affine_iff hs hr).mpr he)
    · exact Or.inr ⟨c,hc,hb,(h.gauge_iff hs hi' hc hb).mpr he⟩

end Planar.Geometry
