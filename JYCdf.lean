import JYWeighted
import JYIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

theorem radial_cdf (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (y : ℝ) :
    weighted ((radialMeasure n s (radius s f)).map (BP.time s)) (Iic y) =
      weighted ((sampling f).map (information f)) (Iic y) := by
  have hr := MT.law_adm hf hn
  rw [radial_weight hr hs,hf.weighted_info]
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · have ht := ((T_strict s).monotone hy.le).trans_eq (T_zero s)
    rw [if_neg (not_le.mpr hy),Ioc_eq_empty_of_le ht,Measure.restrict_empty,
      lintegral_zero_measure,add_zero,
      (mul_eq_zero.mp (p_zero (info_nn hf) hy)).resolve_left (Real.exp_pos _).ne',
      ENNReal.ofReal_zero]
  · rw [if_pos le_rfl,T_zero,Ioc_self,Measure.restrict_empty,lintegral_zero_measure,add_zero,
      tilt_info hf,radius_power hf hn]
    have h := K_T s f 0
    rw [T_zero] at h
    rw [h]
  have ht := MT.T_mem s hy
  obtain ⟨hi,he⟩ := primitive hf hn ht
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 (T s y))] slopeN n (radius s f) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => slopeN_nn hr (interval_initial _ _ h)
  have hv : 0 ≤ radius s f 0 ^ n := by
    rw [radius_power hf hn]
    exact mul_nonneg hf.M_eq.1.le measureReal_nonneg
  rw [if_pos hy.le,← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← ENNReal.ofReal_add hv (integral_nonneg_of_ae hp),he,add_sub_cancel,
    tilt_info hf,radius_power hf hn,K_T]

theorem radial_time (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (radialMeasure n s (radius s f)).map (BP.time s) = (sampling f).map (information f) := by
  let μ := (radialMeasure n s (radius s f)).map (BP.time s)
  let ν := (sampling f).map (information f)
  have he : ∀ y, weighted μ (Iic y) = weighted ν (Iic y) := radial_cdf hf hn hs
  have hv : ∀ y, weighted ν (Iic y) < ⊤ := BL.weighted_finite hf
  haveI : IsLocallyFiniteMeasure (weighted ν) :=
    ⟨fun x => ⟨Iic (x+1),Iic_mem_nhds (by linarith),hv (x+1)⟩⟩
  have hh : weighted ν = weighted μ := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [← Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
      (hv a).ne,measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
      ((he a).trans_lt (hv a)).ne,he a,he b]
  exact (cancel_weighted μ).symm.trans (by rw [← hh,cancel_weighted])

end Planar.JY
