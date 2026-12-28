import JHTailMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem q_integrable (a : ℝ) : IntegrableOn (q a) (Ioi 0) := by
  apply Integrable.mono (HD.w_int 0) (Continuous.aestronglyMeasurable (by unfold q;fun_prop))
  filter_upwards with u
  simp only [Real.norm_eq_abs,HD.w,pow_zero,mul_one,abs_of_pos (Real.exp_pos _),
    abs_of_pos (show 0 < q a u from Real.exp_pos _)]
  exact q_le a u

theorem tail_density (ha : 0 < a) :
    (normalBelow (-a)).map (fun x => a*(-a-x)) =
      (volume.restrict (Ici (0:ℝ))).withDensity (fun u => ENNReal.ofReal (q a u / j a 0)) := by
  have hp := j_pos ha
  have hi : Integrable (fun u => q a u / j a 0) (volume.restrict (Ioi (0:ℝ))) :=
    (q_integrable a).div_const _
  have hf : Measurable (fun x => a*(-a-x)) := by fun_prop
  ext A hA
  have he : (∫ x, A.indicator (1 : ℝ → ℝ) (a*(-a-x)) ∂normalBelow (-a)) =
      ((normalBelow (-a)).map (fun x => a*(-a-x))).real A := by
    rw [← integral_indicator_one hA,integral_map hf.aemeasurable
      (Measurable.indicator measurable_one hA).aestronglyMeasurable]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ A),← Measure.real,← he,tail_cond ha,
    withDensity_apply _ hA,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (Eventually.of_forall fun u => div_nonneg (Real.exp_pos _).le hp.le),
    ← integral_indicator hA,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ A <;> simp [hu]

end Planar.JH
