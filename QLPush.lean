import QLFiber

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

theorem push_noise (k : ℕ) (hD : 0 < D) :
    (raw k).map (blockN k D) =
      volume.withDensity (fun x => ENNReal.ofReal (density k D x)) := by
  have hu : (raw k).map (Prod.map id (unif k)) = CX.noise.prod (Center.cube k) := by
    rw [raw,← Measure.map_prod_map _ _ measurable_id (unif_cont k).measurable,
      Measure.map_id,unif_map]
  rw [← push k hD,← hu,Measure.map_map (block_cont _ _).measurable
    (measurable_id.prodMap (unif_cont k).measurable)]
  rfl

theorem density_lintegral (k : ℕ) (hD : 0 < D) :
    (∫⁻ x, ENNReal.ofReal (density k D x)) = 1 := by
  have h := congrArg (fun μ : Measure (X k) => μ univ) (push_noise k hD).symm
  simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.map_apply (blockN_cont _ _).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ] using h

theorem density_int (k : ℕ) (hD : 0 < D) : Integrable (density k D) := by
  refine ⟨(density_meas k D).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (density_nn k hD))).mpr ?_⟩
  rw [density_lintegral k hD]
  exact ENNReal.one_lt_top

theorem density_integral (k : ℕ) (hD : 0 < D) : (∫ x, density k D x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (density_nn k hD))
    (density_meas k D).aestronglyMeasurable,density_lintegral k hD,ENNReal.toReal_one]

end Planar.QL
