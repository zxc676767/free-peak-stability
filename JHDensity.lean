import JHShift

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


variable {u v : ℝ}

def density (u v t : ℝ) := ∫ y, kernel u (v*(y+α)) t ∂half

theorem kernel_nn (hu : 0 < u) (v t : ℝ) (y : ℝ) : 0 ≤ kernel u (v*(y+α)) t :=
  (kernel_pos hu _ _).le

theorem kernel_bound (hu : 0 < u) (v t : ℝ) (y : ℝ) :
    ‖kernel u (v*(y+α)) t‖ ≤ u⁻¹ * (1/TG.K) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn hu _ _ _)]
  exact kernel_le hu _ _

theorem kernel_integrable (hu : 0 < u) (v t : ℝ) :
    Integrable (fun y => kernel u (v*(y+α)) t) half :=
  (integrable_const _).mono' (Continuous.aestronglyMeasurable (by unfold kernel TG.G;fun_prop))
    (Eventually.of_forall (kernel_bound hu _ _))

theorem density_cont (hu : 0 < u) (v : ℝ) : Continuous (density u v) := by
  unfold density
  apply continuous_of_dominated (bound:=fun _ => u⁻¹ * (1/TG.K))
  · exact fun t => (kernel_integrable hu v t).1
  · exact fun t => Eventually.of_forall (kernel_bound hu _ _)
  · exact integrable_const _
  exact Eventually.of_forall fun y => by unfold kernel TG.G;fun_prop

theorem density_pos (hu : 0 < u) (v t : ℝ) : 0 < density u v t := by
  apply (integral_pos_iff_support_of_nonneg (kernel_nn hu v t) (kernel_integrable hu v t)).mpr
  have he : Function.support (fun y => kernel u (v*(y+α)) t) = univ :=
    eq_univ_of_forall fun _ => (kernel_pos hu _ _).ne'
  rw [he,measure_univ]
  exact zero_lt_one


private theorem pdf_one (hu : 0 < u) (v : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    limitLaw u v A = ∫⁻ y, ∫⁻ t in A, ENNReal.ofReal (kernel u (v*(y+α)) t) ∂volume ∂half := by
  rw [limitLaw,Measure.map_apply (sum_meas _ _) hA,Measure.prod_apply (sum_meas _ _ hA)]
  apply lintegral_congr
  intro y
  change QE.normal ((fun x => v*(y+α)+u*x) ⁻¹' A) = _
  exact shift_kernel hu _ hA

private theorem pdf_two (u v : ℝ) (A : Set ℝ) :
    (∫⁻ y, ∫⁻ t in A, ENNReal.ofReal (kernel u (v*(y+α)) t) ∂volume ∂half) =
      ∫⁻ t in A, ∫⁻ y, ENNReal.ofReal (kernel u (v*(y+α)) t) ∂half := by
  apply lintegral_lintegral_swap
  change AEMeasurable (fun z : ℝ × ℝ => ENNReal.ofReal (kernel u (v*(z.1+α)) z.2)) _
  exact (((kernel_cont u).comp (show Continuous (fun z : ℝ × ℝ => (v*(z.1+α),z.2))
    by fun_prop)).measurable.ennreal_ofReal).aemeasurable

private theorem pdf_three (hu : 0 < u) (v t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (kernel u (v*(y+α)) t) ∂half) = ENNReal.ofReal (density u v t) := by
  unfold density
  rw [ofReal_integral_eq_lintegral_ofReal (kernel_integrable hu v t)
    (Eventually.of_forall (kernel_nn hu v t))]

theorem limit_density (hu : 0 < u) (v : ℝ) :
    limitLaw u v = volume.withDensity (fun t => ENNReal.ofReal (density u v t)) := by
  ext A hA
  rw [withDensity_apply _ hA,pdf_one hu v _ hA,pdf_two]
  apply lintegral_congr
  exact pdf_three hu v
theorem continuous_density (hu : 0 < u) (v : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧
      limitLaw u v = volume.withDensity (fun t => ENNReal.ofReal (f t)) :=
  ⟨_,density_cont hu v,density_pos hu v,limit_density hu v⟩

end Planar.JH
