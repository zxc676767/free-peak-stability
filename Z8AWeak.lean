import Z8AConv
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


variable {N : ℕ → ℕ} {g : ∀ i, Space (N i) → ℝ} {α : ℝ}

theorem noise_diff (a : ℝ) : ∀ᵐ u ∂noise, u ≠ a := by
  have h : noise ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  exact (measure_zero_iff_ae_nmem.mp (h (measure_singleton a))).mono (fun u hu => hu)

theorem tilt_limit (hf : ∀ i, Law 0 (g i)) (hp : 0 < α)
    (h : ∀ x ≠ t, Tendsto (fun i => QC.cdf (g i) x) atTop
      (𝓝 (probBelow unitM (wf a t c) x))) (hy : t < y) :
    Tendsto (fun i => tiltCDF (sampling (g i)) (QC.standardized (g i)) α y) atTop
      (𝓝 (tiltCDF unitM (wf a t c) α y)) := by
  letI (i : ℕ) := (hf i).sampling_prob
  letI := Z7.uprob
  simp_rw [tilt_as_cdf (μ:=unitM) (wf_meas _ _ _) hp y,tilt_as_cdf (std_meas (hf _)) hp y]
  refine Tendsto.const_mul _ (Tendsto.sub ?_ (tendsto_const_nhds.sub (h y hy.ne')))
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro i
    have hm : Monotone (probBelow (sampling (g i)) (QC.standardized (g i))) := by
      intro v w hvw
      exact measureReal_mono (fun x hx => le_trans hx hvw)
    exact (measurable_const.sub (hm.measurable.comp
      (measurable_const.sub (measurable_id.div_const _)))).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    filter_upwards with u
    simp only [probBelow,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
    exact sub_le_self _ measureReal_nonneg
  · filter_upwards [noise_diff ((y-t)*α)] with u hu
    have e : y-u/α ≠ t := by
      intro h
      exact hu ((div_eq_iff hp.ne').mp (by linarith only [h]))
    exact tendsto_const_nhds.sub (h _ e)

theorem variance_zero (hf : ∀ i, Law 0 (g i)) (hv : ∀ i, 0 < BL.variance (g i))
    (ha : 0 < a) (hc : 0 < c)
    (h : ∀ x ≠ t, Tendsto (fun i => QC.cdf (g i) x) atTop
      (𝓝 (unitM.real {u | t+c*Z8C.cap a u ≤ x}))) :
    Tendsto (fun i => BL.variance (g i)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall (fun i => hb.trans (hv i)),?_⟩
  intro b hb
  let α := Real.sqrt b
  have hp : 0 < α := Real.sqrt_pos.mpr hb
  have h₁ := tilt_limit (a:=a) (c:=c) (t:=t) hf hp h
    (show t < t+c*(1/4) from lt_add_of_pos_right _ (by positivity))
  have h₂ := tilt_limit (a:=a) (c:=c) (t:=t) hf hp h
    (show t < t+c*(1/2) from lt_add_of_pos_right _ (by positivity))
  have h₃ := tilt_limit (a:=a) (c:=c) (t:=t) hf hp h
    (show t < t+c*(3/4) from lt_add_of_pos_right _ (by positivity))
  obtain ⟨z,hz₁,hz₂⟩ := exists_between (strict_wf ha hc hp t)
  filter_upwards [(h₂.pow 2).eventually_lt_const hz₁,(h₁.mul h₃).eventually (lt_mem_nhds hz₂)]
    with i hi hj
  by_contra! he
  exact (lt_trans hi hj).not_le (mix_weighted (hf i) (hv i) hp (Real.sqrt_le_sqrt he)
    (show ((t+c*(1/4))+(t+c*(3/4)))/2=t+c*(1/2) by ring))

end Planar.Z8A