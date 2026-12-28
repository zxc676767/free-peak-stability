import PlaneShape
import Profiles
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Planar.Geometry

/-! # Uniform height law on the positive set of a planar shape

The law here is the actual push-forward of normalized Lebesgue measure
and uses no artificial values at zero outside the positive set. -/

def uniformPositive (g : Plane → ℝ) : Measure Plane :=
  (volume (positive g))⁻¹ • (volume.restrict (positive g))

def heightLaw (g : Plane → ℝ) : Measure ℝ := (uniformPositive g).map g

variable {g f : Plane → ℝ} {t q s α : ℝ}

theorem Shape.positive_meas (h : Shape g) : MeasurableSet (positive g) :=
  measurableSet_lt measurable_const h.usc.measurable

theorem Shape.volume_positive (h : Shape g) :
    0 < volume (positive g) ∧ volume (positive g) < ∞ := by
  apply ENNReal.toReal_pos_iff.mp
  exact (show 0 < area (positive g) by rw [h.area_positive]; exact h.pos)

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
    (heightLaw g).real (Ici t) = (radius g t)^2 := by
  rw [h.radius_sq ht, ← h.area_positive, heightLaw,
    map_measureReal_apply h.usc.measurable measurableSet_Ici]
  change (uniformPositive g).real (level g t) = _
  rw [uniformPositive, Measure.real, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' h.positive_meas, inter_eq_left.mpr (level_sub g ht),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

theorem Shape.profile_of_radius (h : Shape g) (hr : Radius (radius g)) :
    Profile (radius g) (heightLaw g) :=
  ⟨hr, h.height_support, fun _ ht => h.height_tail ht.1⟩

theorem Shape.height_integral (h : Shape g) {k : ℝ → ℝ} (hk : Measurable k) :
    (∫ u, k u ∂heightLaw g) =
      (∫ x in positive g, k (g x)) / area (positive g) := by
  rw [heightLaw, integral_map h.usc.measurable.aemeasurable hk.aestronglyMeasurable,
    uniformPositive, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  rfl

theorem Shape.P_eq (h : Shape g) (q : ℝ) :
    P (heightLaw g) q =
      q*(q+1)/2 * ((∫ x in positive g, (g x)^(q-1)) / area (positive g)) := by
  rw [P, h.height_integral (k := fun x => x^(q-1)) (measurable_id.pow_const (q-1))]

/-- The class of planar upper semicontinuous s-concave probability densities.
Compactness of the support and existence of a peak are consequences. -/
structure SDensity (s : ℝ) (f : Plane → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : (∫ x, f x) = 1
  usc : UpperSemicontinuous f
  concave : ConcaveOn ℝ (positive f) (fun x => (f x)^s)

def normalizer (s : ℝ) (g : Plane → ℝ) := ∫ x, (g x)^(1/s)
def fromShape (s : ℝ) (g : Plane → ℝ) (x : Plane) := (g x)^(1/s) / normalizer s g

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

theorem Shape.pow_integrable (h : Shape g) (hs : 0 < s) :
    Integrable (fun x => (g x)^(1/s)) := by
  have hm : Measurable (fun x => (g x)^(1/s)) := h.usc.measurable.pow_const _
  have hi : Integrable ((positive g).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff h.positive_meas).mpr
      (integrableOn_const.mpr (Or.inr h.volume_positive.2))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.nonneg x) _)]
  by_cases hx : x ∈ positive g
  · rw [indicator_of_mem hx]
    exact Real.rpow_le_one (h.nonneg x) (h.upper x) (one_div_pos.mpr hs).le
  · rw [indicator_of_not_mem hx,
      le_antisymm (not_lt.mp (show ¬0 < g x from hx)) (h.nonneg x),
      Real.zero_rpow (one_div_pos.mpr hs).ne']

theorem Shape.normalizer_pos (h : Shape g) (hs : 0 < s) : 0 < normalizer s g := by
  apply (integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (h.nonneg x) _)
    (h.pow_integrable hs)).mpr
  apply h.volume_positive.1.trans_le
  apply measure_mono
  exact fun x hx => (Real.rpow_pos_of_pos (show 0 < g x from hx) (1/s)).ne'

theorem Shape.fromShape_support (h : Shape g) (hs : 0 < s) :
    positive (fromShape s g) = positive g := by
  ext x
  change 0 < (g x)^(1/s)/normalizer s g ↔ 0 < g x
  constructor
  · intro hp
    by_contra hx
    rw [le_antisymm (not_lt.mp hx) (h.nonneg x), Real.zero_rpow (one_div_pos.mpr hs).ne',
      zero_div] at hp
    exact (lt_irrefl _ hp)
  · exact fun hx => div_pos (Real.rpow_pos_of_pos hx _) (h.normalizer_pos hs)

theorem Shape.fromShape_density (h : Shape g) (hs : 0 < s) : SDensity s (fromShape s g) := by
  have hz := h.normalizer_pos hs
  refine ⟨fun x => div_nonneg (Real.rpow_nonneg (h.nonneg x) _) hz.le,
    (h.pow_integrable hs).div_const _, ?_, usc_pow_div h.usc h.nonneg (one_div_pos.mpr hs) hz, ?_⟩
  · unfold fromShape
    rw [integral_div]
    exact div_self hz.ne'
  · have he : (fun x => (fromShape s g x)^s) = fun x => g x/(normalizer s g)^s := by
      ext x
      rw [fromShape, Real.div_rpow (Real.rpow_nonneg (h.nonneg x) _) hz.le, one_div,
        Real.rpow_inv_rpow (h.nonneg x) hs.ne']
    rw [h.fromShape_support hs, he]
    refine ⟨h.concave.1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (h.concave.2 hx hy ha hb hab)
      (Real.rpow_nonneg hz.le _)

end Planar.Geometry
