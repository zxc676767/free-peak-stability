import QYBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

/-- The random variable is defined on the support of V. Extending
by zero avoids imposing any measurability on D outside [0,1]. -/
def Y (D : ℝ → ℝ) : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (fun t => 1 - (1-D t)/t)

theorem Y_eq (D : ℝ → ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Y D t = 1 - (1-D t)/t := indicator_of_mem ht _

theorem Y_cdf {μ : Measure ℝ} (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*cdfL μ t)
    (ht : t ∈ Ioo (0:ℝ) 1) : Y D t = 1-cdfL μ t := by
  rw [Y_eq D ht,he t ht,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']

theorem Y_mem (h : Radius D) (ht : t ∈ Ioo (0:ℝ) 1) : Y D t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨μ,hμ,_,he⟩ := h.law
  rw [Y_cdf he ht]
  exact ⟨sub_nonneg.mpr (cdfL_mem μ t).2,sub_le_self _ (cdfL_mem μ t).1⟩

theorem Y_nice (h : Radius D) : Nice (Y D) := by
  obtain ⟨μ,hμ,_,he⟩ := h.law
  refine nice_mem ?_ (fun _ ht => Y_mem h ht)
  have e : Y D = (Ioo (0:ℝ) 1).indicator (fun t => 1-cdfL μ t) := by
    ext t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · rw [Y_cdf he ht,indicator_of_mem ht]
    · simp [Y,ht]
  rw [e]
  exact (measurable_const.sub (cdfL_measurable μ)).indicator measurableSet_Ioo

theorem Y_anti (h : Radius D) : AntitoneOn (Y D) (Ioo (0:ℝ) 1) := by
  obtain ⟨μ,hμ,_,he⟩ := h.law
  intro x hx y hy hxy
  rw [Y_cdf he hx,Y_cdf he hy]
  exact sub_le_sub_left (cdfL_mono μ hxy) _

theorem Y_cont (h : Radius D) : ContinuousOn (Y D) (Ioo (0:ℝ) 1) := by
  have hc := h.concave.continuousOn_interior
  rw [interior_Icc] at hc
  apply ContinuousOn.congr _ (fun t ht => Y_eq D ht)
  exact continuousOn_const.sub ((continuousOn_const.sub hc).div continuousOn_id
    (fun _ ht => ht.1.ne'))

theorem quantile_radius (h : Radius D) (hq : 0 < q) (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile ((piLaw q).map (Y D)) (1-u) = Y D (V q u) := by
  rw [piLaw,Measure.map_map (Y_nice h).meas (V_meas q)]
  apply quantile_uniform ((Y_nice h).meas.comp (V_meas q)) _ _ hu
  · apply (Y_cont h).comp _ (fun _ hu' => V_mem hq hu')
    exact fun x hx => (Real.continuousAt_rpow_const x (1/(q+1))
      (Or.inl hx.1.ne')).continuousWithinAt
  · intro x hx y hy hxy
    exact Y_anti h (V_mem hq hx) (V_mem hq hy)
      (Real.rpow_le_rpow hx.1.le hxy (by positivity))

end Planar.QY

