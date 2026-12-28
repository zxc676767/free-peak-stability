import Shared
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Layer integrals for probability laws supported on the closed unit interval.
The strict distribution function uses the left limit at atoms.
Two independent draws are modelled by the product probability measure. -/

noncomputable section
open MeasureTheory Set
namespace Planar

def cdfL (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Iio t)
def momR (μ : Measure ℝ) (q : ℝ) : ℝ := ∫ x, x ^ q ∂μ
def momH (μ : Measure ℝ) (q : ℝ) : ℝ := ∫ x, x ^ q * (1 - x) ∂μ
def minMoment (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, min x.1 x.2 ^ (q+1) ∂(μ.prod μ)
def momW (μ : Measure ℝ) (q : ℝ) : ℝ :=
  2 * momH μ q + minMoment μ q - (momR μ q)^2

theorem cdfL_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (cdfL μ) := by
  intro x y h
  exact measureReal_mono (Iio_subset_Iio h)

theorem cdfL_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (cdfL μ) := (cdfL_mono μ).measurable

theorem cdfL_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    cdfL μ t ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem kernel_val {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (∫ t in Ioc (0:ℝ) x, q * t ^ (q - 1)) = x ^ q := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hx,
    integral_rpow (Or.inl (by linarith : -1 < q - 1)), sub_add_cancel,
    Real.zero_rpow hq.ne', sub_zero, mul_div_cancel₀ _ hq.ne']

private theorem kernel_int {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => q * t ^ (q - 1)) (Ioo (0:ℝ) 1) := by
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
    (by linarith : -1 < q - 1)).const_mul q

/-- Integrate the survival function with a power weight. No assumption of
atomlessness is imposed on the law of the observable. -/
theorem tail_pow {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {A : Ω → ℝ} (hm : Measurable A)
    (hs : ∀ᵐ x ∂ν, A x ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) :
    (∫ x, A x ^ q ∂ν) = rho q (fun t => ν.real {x | t ≤ A x}) := by
  classical
  let κ : ℝ → ℝ := fun t => q * t ^ (q-1)
  let m := volume.restrict (Ioc (0:ℝ) 1)
  let f : Ω → ℝ → ℝ := fun x t => if t ≤ A x then κ t else 0
  have hi : Integrable κ m := integrableOn_Ioc_iff_integrableOn_Ioo.mpr (kernel_int hq)
  have hi' : Integrable (fun z : Ω × ℝ => κ z.2) (ν.prod m) := by
    simpa only [one_mul] using (integrable_const (μ := ν) (1:ℝ)).mul_prod hi
  have hj : Integrable (Function.uncurry f) (ν.prod m) := by
    have e : Function.uncurry f = ({z : Ω × ℝ | z.2 ≤ A z.1} : Set (Ω × ℝ)).indicator
        (fun z => κ z.2) := by
      ext z
      simp only [Function.uncurry, f, Set.indicator, Set.mem_setOf_eq]
    rw [e]
    exact hi'.indicator (measurableSet_le measurable_snd (hm.comp measurable_fst))
  calc
    _ = ∫ x, ∫ t, f x t ∂m ∂ν := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      have he : f x = (Iic (A x)).indicator κ := by
        ext t
        simp only [f, Set.indicator, mem_Iic]
      rw [he]
      unfold m
      rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hx.2]
      exact (kernel_val hx.1 hq).symm
    _ = ∫ t, ∫ x, f x t ∂ν ∂m := integral_integral_swap hj
    _ = _ := by
      unfold m rho
      rw [← integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards with t
      have he : (fun x => f x t) = ({x | t ≤ A x} : Set Ω).indicator (fun _ => κ t) := by
        ext x
        simp only [f, Set.indicator, Set.mem_setOf_eq]
      rw [he, integral_indicator_const _ (measurableSet_le measurable_const hm), smul_eq_mul]
      exact mul_comm _ _


private theorem rho_pow_one {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioo (0:ℝ) 1, q * t ^ (q-1)) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, kernel_val zero_le_one hq, Real.one_rpow]

private theorem weighted_integrable {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ}
    (hm : Measurable f) (hf : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun t : ℝ => (q * t ^ (q-1)) * f t) (Ioo (0:ℝ) 1) := by
  have h : Integrable (fun t : ℝ => q * t ^ (q-1))
      (volume.restrict (Ioo (0:ℝ) 1)) := kernel_int hq
  have hf' : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C := by
    refine ⟨1, fun t => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hf t).1]
    exact (hf t).2
  simpa only [mul_comm (f _)] using h.bdd_mul hm.aestronglyMeasurable hf'

private theorem rho_pow_compl {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ}
    (hm : Measurable f) (hf : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    rho q (fun t => 1 - f t) = 1 - rho q f := by
  unfold rho
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (kernel_int hq) (weighted_integrable hq hm hf), rho_pow_one hq]

private theorem rho_pow_compl_sq {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ}
    (hm : Measurable f) (hf : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    rho q (fun t => (1 - f t)^2) = 1 - 2 * rho q f + rho q (fun t => f t ^ 2) := by
  have h2 := weighted_integrable hq (f := fun t => f t ^ 2)
    (hm.pow_const 2) (fun t => ⟨sq_nonneg _, pow_le_one₀ (hf t).1 (hf t).2⟩)
  have h1 : IntegrableOn (fun t : ℝ => 2 * (q * t ^ (q-1) * f t)) (Ioo (0:ℝ) 1) :=
    (weighted_integrable hq hm hf).const_mul 2
  have he : (fun t : ℝ => q * t ^ (q-1) * (1 - f t)^2) =
      (fun t : ℝ => (q * t ^ (q-1) - 2 * (q * t ^ (q-1) * f t)) + q * t ^ (q-1) * f t ^ 2) := by
    ext t
    ring
  unfold rho
  have h3 : IntegrableOn (fun t : ℝ => q * t ^ (q-1) - 2 * (q * t ^ (q-1) * f t)) (Ioo (0:ℝ) 1) :=
    (kernel_int hq).sub h1
  rw [he, integral_add h3 h2, integral_sub (kernel_int hq) h1,
    rho_pow_one hq, integral_const_mul]

private theorem rho_to_pi (q : ℝ) (f : ℝ → ℝ) : rho (q+1) f = piM q f := by
  simp [rho, piM]

private theorem surv_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Ici t) = 1 - cdfL μ t := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, measureReal_univ_eq_one]
  rfl

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}

theorem layer_R (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    rho q (cdfL μ) = 1 - momR μ q := by
  have h : momR μ q = rho q (fun t => 1 - cdfL μ t) := by
    rw [momR, tail_pow μ (A := fun x => x) measurable_id hs hq]
    apply congrArg (rho q)
    ext t
    exact surv_one μ t
  rw [h, rho_pow_compl hq (cdfL_measurable μ) (cdfL_mem μ)]
  ring

private theorem pow_int (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun x : ℝ => x ^ q) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (measurable_id.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
  exact Real.rpow_le_one hx.1 hx.2 hq.le

theorem moment_diff (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    momH μ q = momR μ q - momR μ (q + 1) := by
  unfold momH momR
  rw [← integral_sub (pow_int hs hq) (pow_int hs (by linarith : 0 < q+1))]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [Real.rpow_add_one' hx.1 (by linarith : q + 1 ≠ 0)]
  ring

theorem layer_H (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    piM q (cdfL μ) - rho q (cdfL μ) = momH μ q := by
  rw [← rho_to_pi, layer_R hs (by linarith : 0 < q + 1), layer_R hs hq, moment_diff hs hq]
  ring

theorem layer_min (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    minMoment μ q = 1 - 2 * piM q (cdfL μ) + piM q (fun t => cdfL μ t ^ 2) := by
  let A := fun x : ℝ × ℝ => min x.1 x.2
  have hm : Measurable A := measurable_fst.min measurable_snd
  have ha : ∀ᵐ x ∂μ.prod μ, A x ∈ Icc (0:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (hm measurableSet_Icc)).mpr
    filter_upwards [hs] with x hx
    filter_upwards [hs] with y hy
    exact ⟨le_min hx.1 hy.1, (min_le_left x y).trans hx.2⟩
  have hq' : 0 < q + 1 := by linarith
  calc
    minMoment μ q = rho (q+1) (fun t => (μ.prod μ).real {x | t ≤ A x}) :=
      tail_pow (μ.prod μ) hm ha hq'
    _ = rho (q+1) (fun t => (1 - cdfL μ t)^2) := by
      apply congrArg (rho (q+1))
      ext t
      have he : {x : ℝ × ℝ | t ≤ A x} = (Ici t) ×ˢ (Ici t) := by
        ext x
        exact (le_min_iff : t ≤ min x.1 x.2 ↔ t ≤ x.1 ∧ t ≤ x.2)
      rw [he, measureReal_prod_prod, surv_one, sq]
    _ = _ := by
      rw [rho_pow_compl_sq hq' (cdfL_measurable μ) (cdfL_mem μ), rho_to_pi, rho_to_pi]

theorem layer_W (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    piM q (fun t => cdfL μ t ^ 2) - (rho q (cdfL μ)) ^ 2 = momW μ q := by
  rw [momW, layer_min hs hq, ← layer_H hs hq, layer_R hs hq]
  ring

omit [IsProbabilityMeasure μ] in
theorem momH_nonneg (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (_hq : 0 < q) :
    0 ≤ momH μ q := by
  apply integral_nonneg_of_ae
  filter_upwards [hs] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.1 _) (sub_nonneg.mpr hx.2)

theorem momH_eq_zero_iff (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    momH μ q = 0 ↔ ∀ᵐ x ∂μ, x = 0 ∨ x = 1 := by
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ => x ^ q * (1 - x) := by
    filter_upwards [hs] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (sub_nonneg.mpr hx.2)
  have hi : Integrable (fun x : ℝ => x ^ q * (1 - x)) μ := by
    apply ((pow_int hs hq).sub (pow_int hs (by linarith : 0 < q+1))).congr
    filter_upwards [hs] with x hx
    simp only [Pi.sub_apply, Real.rpow_add_one' hx.1 (by linarith : q + 1 ≠ 0)]
    ring
  rw [momH, integral_eq_zero_iff_of_nonneg_ae hnn hi]
  constructor
  · intro he
    filter_upwards [he, hs] with x h hx
    rcases mul_eq_zero.mp h with h0|h1
    · exact .inl ((Real.rpow_eq_zero_iff_of_nonneg hx.1).mp h0).1
    · exact .inr (sub_eq_zero.mp h1).symm
  · intro he
    filter_upwards [he] with x hx
    rcases hx with rfl|rfl <;> simp [Real.zero_rpow hq.ne']

open Filter Topology in
theorem cdfL_left (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    ContinuousWithinAt (cdfL ν) (Iio t) t := by
  let F : ℝ → ℝ → ℝ := fun y => (Iio y).indicator (fun _ => 1)
  have he : cdfL ν = (fun y => ∫ x, F y x ∂ν) := by
    ext y
    simp [cdfL, F, integral_indicator_const _ measurableSet_Iio]
  rw [he]
  change Tendsto (fun y => ∫ x, F y x ∂ν) (𝓝[<] t) (𝓝 (∫ x, F t x ∂ν))
  apply tendsto_integral_filter_of_norm_le_const (F := F) (f := F t)
  · exact Eventually.of_forall (fun _ =>
      (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
  · refine ⟨1, Eventually.of_forall fun y => Eventually.of_forall fun x => ?_⟩
    by_cases h : x < y <;> simp [F, Set.indicator, h]
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases h : x < t
    · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
      simp [F, Set.indicator, h, hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h' : ¬x < y := fun hxy => h (lt_trans hxy hy)
      simp [F, Set.indicator, h, h']

end Planar
