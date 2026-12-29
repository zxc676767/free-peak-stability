import Z7NLat
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open JP JA Z7P
variable {c D : ℝ}

theorem mixture (hc₀ : c < 1) (hD : 0 < D) (γ : ℝ)
    {n : ℕ → ℕ} {A L : ℕ → ℝ} {u v : ℝ}
    (hn : Tendsto n atTop atTop) (hL : Tendsto L atTop atTop)
    (hu : 0 < u)
    (hr : Tendsto (fun j => Real.sqrt (A j)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => Real.sqrt (n j:ℝ)/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => JA.compare (latLaw c γ (rad D (n j)) (n j)) (A j) (t*L j))
      atTop (𝓝 ((limitLaw c u (γ/D*v)).real (Iic t))) := by
  rw [limit_cdf c hu]
  have he (j : ℕ) :
      JA.compare (latLaw c γ (rad D (n j)) (n j)) (A j) (t*L j) =
      ∫ y, QC.Phi ((t*L j - lat c γ (rad D (n j)) (n j) y)/Real.sqrt (A j)) ∂CX.noise := by
    have h : Measurable (fun y => QC.Phi ((t*L j-y)/Real.sqrt (A j))) :=
      QS.Phi_cont.measurable.comp (by fun_prop)
    rw [JA.compare,latLaw,integral_map (lat_meas _ _ _ _).aemeasurable h.aestronglyMeasurable]
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) _
    (integrable_const _) (fun j => Eventually.of_forall fun _ => QE.norm_Phi _)
  · filter_upwards [CX.noise_nonneg] with y hy
    apply QS.Phi_cont.continuousAt.tendsto.comp
      (f:=fun j => (t*L j - lat c γ (rad D (n j)) (n j) y)/Real.sqrt (A j))
    have ht := (((latent_limit hc₀ hD γ hy).comp hn).mul hc).const_sub t
    rw [mul_right_comm _ (core c y) v] at ht
    apply (ht.div hr hu.ne').congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hL.eventually (eventually_gt_atTop 0)]
      with j hj hl
    simp only [Function.comp_apply,Pi.div_apply]
    rw [div_mul_div_cancel₀ (show Real.sqrt (n j) ≠ 0 by positivity),
      ← div_div_div_cancel_right₀ hl.ne' (t*L j - _) _,sub_div (t*L j) _ (L j),
      mul_div_cancel_right₀ _ hl.ne']
  · intro j
    exact (QS.Phi_cont.measurable.comp ((measurable_const.sub
      (lat_meas c γ (rad D (n j)) (n j))).div_const _)).aestronglyMeasurable

theorem coupled (hc₀ : c < 1) (hD : 0 < D) (γ : ℝ) {P : ℕ → Measure ℝ} {n : ℕ → ℕ} {A L : ℕ → ℝ} {u v : ℝ}
    (hp : ∀ j, IsProbabilityMeasure (P j))
    (hi : ∀ j, Integrable (fun t : ℝ => t^2) (P j))
    (h0 : Tendsto (fun j => (∫ t, t^2 ∂P j)/(L j)^2) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hu : 0 < u) (_hv : 0 < v)
    (hr : Tendsto (fun j => Real.sqrt (A j)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => Real.sqrt (n j:ℝ)/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => (divide (plus (P j)
        (plus (latLaw c γ (rad D (n j)) (n j)) (center (A j)))) ((L j)^2)).real (Iic t))
      atTop (𝓝 ((limitLaw c u (γ/D*v)).real (Iic t))) := by
  have he := (budget_limit.comp hA).add ((small hp hi h0 hL hu hr).div_const TG.K)
  rw [zero_div,add_zero] at he
  have hm := mixture hc₀ hD γ hn hL hu hr hc t
  have hl := hm.sub he
  have hh := hm.add he
  rw [sub_zero] at hl
  rw [add_zero] at hh
  have hcon := (hA.eventually (eventually_ge_atTop 1)).and (hL.eventually (eventually_gt_atTop 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hcon] with j hj
    letI := hp j
    have h := (abs_le.mp (total_error (latLaw c γ (rad D (n j)) (n j))
      (hi j) hj.1 hj.2 t)).1
    simp only [Function.comp_apply,Pi.sub_apply]
    linarith only [h]
  · filter_upwards [hcon] with j hj
    letI := hp j
    exact sub_le_iff_le_add'.mp (abs_le.mp (total_error (latLaw c γ (rad D (n j)) (n j))
      (hi j) hj.1 hj.2 t)).2

end Planar.Z7N
