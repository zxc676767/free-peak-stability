import JHNormal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


variable {u v : ℝ}

def kernel (u b t : ℝ) := u⁻¹ * (TG.G ((t-b)/u)/TG.K)

theorem kernel_cont (u : ℝ) : Continuous (Function.uncurry (kernel u)) := by
  change Continuous (fun z : ℝ × ℝ => kernel u z.1 z.2)
  unfold kernel TG.G
  fun_prop

theorem kernel_pos (hu : 0 < u) (b t : ℝ) : 0 < kernel u b t :=
  mul_pos (by positivity) (div_pos (TG.G_pos _) TG.K_pos)

theorem kernel_le (hu : 0 < u) (b t : ℝ) : kernel u b t ≤ u⁻¹ * (1/TG.K) := by
  have h : TG.G ((t-b)/u) ≤ 1 := by
    rw [TG.G,Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h TG.K_pos.le) (by positivity)

theorem shift_map (hu : 0 < u) (b : ℝ) : (volume : Measure ℝ).map (fun x => b + u*x) =
    ENNReal.ofReal (u⁻¹) • volume := by
  change (volume : Measure ℝ).map ((b+·) ∘ (u*·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left hu.ne',
    Measure.map_smul,map_add_left_eq_self,abs_of_pos (inv_pos.mpr hu)]

theorem shift_kernel (hu : 0 < u) (b : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    QE.normal ((fun x => b+u*x) ⁻¹' A) = ∫⁻ t in A, ENNReal.ofReal (kernel u b t) := by
  let q := fun t => ENNReal.ofReal (TG.G ((t-b)/u)/TG.K)
  have hq : Measurable q := QE.density_meas.comp (by fun_prop)
  let f := fun x => b+u*x
  have hf : Measurable f := by unfold f;fun_prop
  have he : (fun t => ENNReal.ofReal (kernel u b t)) = fun t => ENNReal.ofReal u⁻¹ * q t := by
    ext t
    exact ENNReal.ofReal_mul (by positivity : 0 ≤ u⁻¹)
  rw [he,lintegral_const_mul _ hq,← lintegral_indicator hA,← smul_eq_mul,
    ← lintegral_smul_measure,← shift_map hu b,lintegral_map (hq.indicator hA) hf,
    QE.normal,withDensity_apply _ (hf hA),← lintegral_indicator (hf hA)]
  apply lintegral_congr
  intro x
  simp [q,f,Set.indicator,hu.ne']

end Planar.JH
