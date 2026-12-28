import DimensionIntegrable
import DimensionPeak
import AnalyticHeightLaw

/-! The height distribution of any Euclidean s-concave density.
For the lower bound on level volume a single homothety about a peak
suffices, without an n-dimensional Brunn-Minkowski theorem. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Planar.Dimension
variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

def M (f : Space n → ℝ) := sSup (range f)
def g (s : ℝ) (f : Space n → ℝ) (x : Space n) := (f x)^s/(M f)^s
def uniform (f : Space n → ℝ) :=
  (volume (positive f))⁻¹ • (volume.restrict (positive f))
def law (s : ℝ) (f : Space n → ℝ) := (uniform f).map (g s f)

theorem Density.M_eq (h : Density s f) (hs : 0 < s) :
    0 < M f ∧ (∀ x, f x ≤ M f) ∧ ∃ z, f z = M f := by
  obtain ⟨z,hz,hm⟩ := h.peak hs
  have he : M f = f z := IsGreatest.csSup_eq ⟨mem_range_self z,by
    rintro _ ⟨x,rfl⟩; exact hm x⟩
  rw [he]
  exact ⟨hz,hm,z,rfl⟩

theorem Density.g_meas (h : Density s f) : Measurable (g s f) :=
  (h.usc.measurable.pow_const _).div_const _

theorem Density.prob (h : Density s f) (hs : 0 < s) : IsProbabilityMeasure (law s f) := by
  haveI : IsProbabilityMeasure (uniform f) := by
    constructor
    rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h.support_pos.ne' (h.support_finite hs).ne]
  exact isProbabilityMeasure_map h.g_meas.aemeasurable

theorem Density.support (h : Density s f) (hs : 0 < s) :
    ∀ᵐ t ∂law s f, t ∈ Ioc (0:ℝ) 1 := by
  rw [law,ae_map_iff h.g_meas.aemeasurable
    (show MeasurableSet {x | x ∈ Ioc (0:ℝ) 1} from measurableSet_Ioc)]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem
    (show MeasurableSet (positive f) from measurableSet_lt measurable_const h.usc.measurable)]
    with x hx
  have hp := Real.rpow_pos_of_pos (h.M_eq hs).1 s
  exact ⟨div_pos (Real.rpow_pos_of_pos hx _) hp,(div_le_one hp).mpr
    (Real.rpow_le_rpow (h.nonneg _) ((h.M_eq hs).2.1 x) hs.le)⟩

theorem Density.tail (h : Density s f) (hs : 0 < s) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)^n ≤ (law s f).real (Ici t) ∧ (law s f).real (Iio t) ≤ n*t := by
  obtain ⟨hp,_,z,hz⟩ := h.M_eq hs
  have hz' : z ∈ positive f := show 0 < f z by rwa [hz]
  have hm : MeasurableSet (positive f) := measurableSet_lt measurable_const h.usc.measurable
  let A := g s f ⁻¹' Ici t ∩ positive f
  have hsub : dilate (positive f) z (1-t) ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    have hc := h.concave.2 hx hz' (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul,hz] at hc
    rw [hom,sub_sub_cancel]
    refine ⟨(le_div_iff₀ (Real.rpow_pos_of_pos hp s)).mpr ?_,
      h.concave.1 hx hz' (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)⟩
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2.le)
      (Real.rpow_nonneg (h.nonneg x) s))) hc
  have hle := measureReal_mono hsub
    (lt_of_le_of_lt (measure_mono inter_subset_right) (h.support_finite hs)).ne
  change area (dilate (positive f) z (1-t)) ≤ area A at hle
  rw [area_dilate _ _ (sub_nonneg.mpr ht.2.le)] at hle
  have hb : (1-t)^n ≤ (law s f).real (Ici t) := by
    rw [law,map_measureReal_apply h.g_meas measurableSet_Ici,uniform,Measure.real,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hm,
      ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (h.area_pos hs)).mpr hle
  haveI := h.prob hs
  refine ⟨hb,?_⟩
  rw [← compl_Ici,measureReal_compl measurableSet_Ici,measureReal_univ_eq_one]
  have hpow := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith [ht.2]) n
  rw [← sub_eq_add_neg] at hpow
  linarith only [hb,hpow]

theorem Density.moment_integrable (h : Density s f) (hs : 0 < s) {p : ℝ} (hp : -1 < p) :
    Integrable (fun x : ℝ => x^p) (law s f) := by
  haveI := h.prob hs
  exact height_regular (C:=n) (h.support hs) (fun _ ht => (h.tail hs ht).2) hp

theorem Density.moment_analytic (h : Density s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (Height.moment (law s f)) (Ioi (-1:ℝ)) :=
  Height.analytic (h.support hs) (fun _ hu => h.moment_integrable hs hu)

theorem Density.moment_derivatives (h : Density s f) (hs : 0 < s)
    {p : ℝ} (hp : -1 < p) (k : ℕ) :
    Integrable (fun x : ℝ => x^p * (Real.log x)^k) (law s f) ∧
    iteratedDeriv k (Height.moment (law s f)) p =
      ∫ x, x^p * (Real.log x)^k ∂law s f :=
  ⟨Height.weighted_integrable (h.support hs) (fun _ hu => h.moment_integrable hs hu) hp k,
    Height.derivatives (h.support hs) (fun _ hu => h.moment_integrable hs hu) hp k⟩

end Planar.Dimension
