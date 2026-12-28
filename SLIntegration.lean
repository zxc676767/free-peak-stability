import SLTaylor

/-! Integrability over a probability space times the second derivative
measure follows from the finite first moment and finite test expectation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.SL

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {φ : ℝ → ℝ}


theorem kernel_measurable : Measurable (Function.uncurry kernel) := by
  unfold Function.uncurry kernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_fst.sub measurable_snd).max measurable_const)
    ((measurable_snd.sub measurable_fst).max measurable_const)

def expectation (μ : Measure Ω) (X : Ω → ℝ) (u : ℝ) := ∫ x, kernel (X x) u ∂μ

theorem expectation_formula (hx : Integrable X μ)
    (h : ConvexOn ℝ univ φ) (hi : Integrable (φ ∘ X) μ) :
    Integrable (expectation μ X) (gradient h).measure ∧
    (∫ u, expectation μ X u ∂(gradient h).measure) =
      (∫ x, φ (X x) ∂μ) - φ 0 - (∫ x, X x ∂μ) * gradient h 0 := by
  let f (x : Ω) u := kernel (X x) u
  have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod (gradient h).measure) :=
    (kernel_measurable.comp_aemeasurable
      (hx.aemeasurable.fst.prodMk measurable_snd.aemeasurable)).aestronglyMeasurable
  have hfi : Integrable (Function.uncurry f) (μ.prod (gradient h).measure) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun x => kernel_integrable (gradient h) (X x)),?_⟩
    change Integrable (fun x => ∫ u, ‖kernel (X x) u‖ ∂(gradient h).measure) μ
    simp_rw [Real.norm_of_nonneg (kernel_nn _ _),kernel_integral h]
    exact (hi.sub (integrable_const _)).sub (hx.mul_const _)
  refine ⟨hfi.integral_prod_right,?_⟩
  change (∫ u, (∫ x, f x u ∂μ) ∂(gradient h).measure) = _
  rw [← integral_integral_swap hfi]
  unfold f
  simp_rw [kernel_integral h]

  have hi' : Integrable (fun x => φ (X x)) μ := hi
  have hi'' : Integrable (fun x => φ (X x) - φ 0) μ := hi'.sub (integrable_const _)
  rw [integral_sub hi'' (hx.mul_const _),integral_sub hi' (integrable_const _),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_mul_const]

theorem call_integrable (hx : Integrable X μ) (u : ℝ) :
    Integrable (fun x => max (X x - u) 0) μ :=
  (hx.sub (integrable_const u)).sup (integrable_const 0)

theorem call_comparison (hx : Integrable X μ) {u v : ℝ} (huv : u ≤ v) :
    (∫ x, max (X x - v) 0 ∂μ) ≤ ∫ x, max (X x - u) 0 ∂μ := by
  apply integral_mono (call_integrable hx _) (call_integrable hx _)
  intro x
  exact max_le_max (sub_le_sub_left huv _) le_rfl

theorem call_decrease (hx : Integrable X μ) {u v : ℝ} (huv : u ≤ v) :
    (∫ x, max (X x - u) 0 ∂μ) ≤ (∫ x, max (X x - v) 0 ∂μ) + (v-u) := by
  have hi := call_integrable hx v
  have h : (∫ x, max (X x - u) 0 ∂μ) ≤ ∫ x, max (X x - v) 0 + (v-u) ∂μ := by
    apply integral_mono (call_integrable hx _) (hi.add (integrable_const _))
    intro x
    change max (X x-u) 0 ≤ max (X x-v) 0 + (v-u)
    apply max_le
    · linarith only [le_max_left (X x-v) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr huv)
  rwa [integral_add hi (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h

theorem strict_interval (hx : Integrable X μ) (hy : Integrable Y ν) {u : ℝ}
    (hs : (∫ x, max (X x - u) 0 ∂μ) < ∫ y, max (Y y - u) 0 ∂ν) :
    ∃ v > u, ∀ t ∈ Ioc u v,
      (∫ x, max (X x - t) 0 ∂μ) < ∫ y, max (Y y - t) 0 ∂ν := by
  refine ⟨u + ((∫ y, max (Y y - u) 0 ∂ν) - ∫ x, max (X x - u) 0 ∂μ) / 2,
    by linarith only [hs], fun t ht => ?_⟩
  exact lt_of_le_of_lt (call_comparison hx ht.1.le)
    (by linarith only [ht.2,hs,call_decrease hy ht.1.le])

theorem expectation_eq (hx : Integrable X μ) (u : ℝ) :
    expectation μ X u = (∫ x, max (X x - u) 0 ∂μ) +
      if 0 < u then 0 else u - ∫ x, X x ∂μ := by
  by_cases hu : 0 < u
  · simp [expectation,kernel,hu]
  have e (x : Ω) : kernel (X x) u = max (X x - u) 0 + (u-X x) := by
    rw [kernel,if_neg hu]
    rcases le_total (X x) u with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  have hi : Integrable (fun x => u-X x) μ := (integrable_const _).sub hx
  simp_rw [expectation,e]
  rw [integral_add (call_integrable hx _) hi,integral_sub (integrable_const _) hx,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,if_neg hu]

end Planar.SL

