import Z9RDerivative
import Z9RExt
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}

open CX

theorem orig_prob (hf : Law 0 f) : IsProbabilityMeasure (original f) := by
  letI := hf.sampling_prob
  exact isProbabilityMeasure_map (info_meas hf).aemeasurable

theorem orig_cdf (hf : Law 0 f) (hx : 0 < x) :
    (original f).real (Iic x) = Z8F.left f x + Z8F.rho f x := by
  rw [original,Measure.real,Measure.map_apply (info_meas hf) measurableSet_Iic]
  exact Z8F.unlift hf hx

theorem orig_neg (hf : Law 0 f) : original f (Iio 0) = 0 := by
  rw [original,Measure.map_apply (info_meas hf) measurableSet_Iio]
  apply measure_mono_null _ (ae_iff.mp (info_nn hf))
  exact fun _ hx => not_le_of_gt hx

theorem rho_law (hf : Law 0 f) :
    Z8F.law f = base.withDensity (fun x => ENNReal.ofReal (Z8F.rho f x)) := by
  classical
  letI := hf.sampling_prob
  have he : (Measure.dirac (0:ℝ)).withDensity (fun x => ENNReal.ofReal (Z8F.rho f x)) = 0 := by
    ext s hs
    rw [withDensity_apply _ hs,setLIntegral_dirac]
    simp [Z8F.rho]
  rw [Z8F.law,Z7.lifted,BP.Z_density _ (info_meas hf),base,withDensity_add_measure,he,add_zero]
  apply withDensity_congr_ae
  filter_upwards [Z8F.rho_ae hf] with x hx
  rw [hx]

theorem Profile.weight_law (h : Profile f R) (hn : 0 < n) (hf : Law 0 f) :
    original f = base.withDensity (fun x => ENNReal.ofReal (weight f R x)) := by
  letI := orig_prob hf
  apply ext_pos (orig_neg hf)
  · rw [withDensity_apply _ measurableSet_Iio]
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero_fun
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx' : x < 0 := hx
    simp [weight,not_lt.mpr hx'.le,hx'.ne]
  · rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]
    simp [base,weight,Measure.real,ENNReal.ofReal_toReal (measure_ne_top (original f) _)]
  intro a b ha hab
  have he : (∫ x in Ioc a b, weight f R x) = (original f).real (Ioc a b) := by
    rw [h.integral_Ioc hn hf ha hab.le,←orig_cdf hf (ha.trans hab),←orig_cdf hf ha,
      ←Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (h.w_int ha hab.le)
  have h₀ : (0:ℝ) ∉ Ioc a b := fun hx => (not_lt.mpr ha.le) hx.1
  rw [base,withDensity_add_measure,Measure.add_apply,withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc,setLIntegral_dirac,if_neg h₀,add_zero,
    ←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h.w_nn),he,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Planar.Z9R
