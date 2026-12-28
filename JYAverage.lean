import JYBind

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

def componentMean (s : ℝ) (f : Space n → ℝ) (u : ℝ) :=
  ∫ t, BP.time s t ∂kernel s f u

theorem comp_time (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (f : Space n → ℝ) (u : ℝ) :
    Integrable (BP.time s) (kernel s f u) ∧ 0 ≤ᵐ[kernel s f u] BP.time s := by
  have hp : 0 ≤ᵐ[U_law n s] BP.time s :=
    (TL.U_mem n s).mono fun _ ht => (MT.time_pos ht).le
  rw [kernel,component]
  split
  next h =>
    rw [HR.given]
    exact ⟨(TL.time_int hn hs).restrict.smul_measure (ENNReal.inv_ne_top.mpr h.2),
      Measure.ae_smul_measure (ae_restrict_of_ae hp) _⟩
  have ht : BP.time s 0 = 0 := by simpa only [T_zero] using time_T s 0
  exact ⟨integrable_dirac,by simp [ht,EventuallyLE]⟩

theorem aggregate_mean (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (componentMean s f) (prior s f) ∧
    (∫ u, componentMean s f u ∂prior s f) = BL.mean f := by
  let m := prior s f
  let P := kernel s f
  let g := BP.time s
  have he : ∀ u, ENNReal.ofReal (componentMean s f u) = ∫⁻ t, ENNReal.ofReal (g t) ∂P u := by
    intro u
    obtain ⟨hi,hp⟩ := comp_time hn hs f u
    exact ofReal_integral_eq_lintegral_ofReal hi hp
  have hp : ∀ u, 0 ≤ componentMean s f u := fun u =>
    integral_nonneg_of_ae (comp_time hn hs f u).2
  have hm : Measurable (componentMean s f) := by
    have hh : Measurable (fun u => (∫⁻ t, ENNReal.ofReal (g t) ∂P u).toReal) :=
      ((Measure.measurable_lintegral (time_meas s).ennreal_ofReal).comp (kernel_meas s f)).ennreal_toReal
    simpa only [← he,ENNReal.toReal_ofReal (hp _)] using hh
  have hl : (∫⁻ u, ENNReal.ofReal (componentMean s f u) ∂m) = ENNReal.ofReal (BL.mean f) := by
    simp_rw [he]
    rw [← Measure.lintegral_bind (kernel_meas s f).aemeasurable
      (time_meas s).ennreal_ofReal.aemeasurable,← mixture hf hn hs,
      lintegral_map (time_meas s).ennreal_ofReal (cost_meas hf)]
    simp only [cost,Function.comp_apply,time_T]
    exact (ofReal_integral_eq_lintegral_ofReal (hf.moments hn hs).1 (info_nn hf)).symm
  have hh : 0 ≤ᵐ[m] componentMean s f := Eventually.of_forall hp
  have hi : Integrable (componentMean s f) m :=
    ⟨hm.aestronglyMeasurable,by rw [hasFiniteIntegral_iff_ofReal hh,hl];exact ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hh] at hl
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hh)
    (integral_nonneg_of_ae (info_nn hf))).mp hl⟩

theorem aggregate_deficit (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ u, Center.mu n s - componentMean s f u ∂prior s f) =
      Center.mu n s - BL.mean f := by
  letI := prior_prob hf hn hs
  obtain ⟨hi,hm⟩ := aggregate_mean hf hn hs
  rw [integral_sub (integrable_const _) hi,hm]
  simp

end Planar.JY
