import ProfileLaw
import Legacy
import Delta
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The one-dimensional normalized Mellin moment.
First transfer the height integral to the positive moments of the auxiliary
law. Then differentiate all its moments under finite-range uniform bounds,
including laws with an atom at zero. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace Planar.Line
open Planar.Delta

def P (ν : Measure ℝ) (v : ℝ) : ℝ := v * ∫ x, x^(v-1) ∂ν

private def heightKernel (q t x : ℝ) : ℝ :=
  if x < t then t^(q-2) else 0

private theorem height_kernel_at_point {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    x^(q-1) = 1 + (1-q) * ∫ t, heightKernel q t x ∂unitM := by
  by_cases hq : q = 1
  · simp [hq]
  have hset : (fun t => heightKernel q t x) =
      (Ioi x).indicator (fun t : ℝ => t ^ (q-2)) := by
    ext t
    simp only [heightKernel, indicator, mem_Ioi]
  have h0 : (0:ℝ) ∉ uIcc x 1 := by
    rw [uIcc_of_le hx.2]
    exact fun h => not_le_of_gt hx.1 h.1
  have hq' : q - 2 ≠ -1 := by intro e; apply hq; linarith
  unfold unitM
  rw [hset, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hx.1.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2,
    integral_rpow (Or.inr ⟨hq', h0⟩), show q-2+1 = q-1 by ring, Real.one_rpow]
  have hn : q-1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp
  ring

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem height_kernel_at_level
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t))
    (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x, heightKernel q t x ∂ν) =
    (1/q) * ((q*t^(q-1))*cdfL μ t) := by
  have hfun : heightKernel q t = (Iio t).indicator (fun _ : ℝ => t ^ (q-2)) := by
    ext x
    simp only [heightKernel, indicator, mem_Iio]
  have hc : ν.real (Iio t) = 1 - (1 - t * cdfL μ t) := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, measureReal_univ_eq_one, he t ht]
  have hpow1 : t^(q-1) = t^(q-2)*t := by
    rw [← Real.rpow_add_one ht.1.ne', show q-2+1 = q-1 by ring]
  rw [hfun, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, hc, hpow1]
  field_simp
  ring

private theorem height_raw (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = (1 - t * cdfL μ t))
    (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧
    (∫ x, x^(q-1) ∂ν) = 1 + (1-q) * ((1/q) * rho q (cdfL μ)) := by
  have hn := nice_mem (cdfL_measurable μ) (fun t _ => cdfL_mem μ t)
  have hA := (hn.ir hq).const_mul (1/q)
  have hK : Integrable (Function.uncurry (heightKernel q)) (unitM.prod ν) := by
    have hm : Measurable (Function.uncurry (heightKernel q)) := by
      have e : Function.uncurry (heightKernel q) =
          ({z : ℝ × ℝ | z.2 < z.1} : Set (ℝ × ℝ)).indicator
            (fun z => z.1 ^ (q-2)) := by
        ext z
        simp only [heightKernel, Function.uncurry, indicator, mem_setOf_eq]
      rw [e]
      exact (measurable_fst.pow_const _).indicator (measurableSet_lt measurable_snd measurable_fst)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with t
      have e : (fun x => Function.uncurry (heightKernel q) (t,x)) =
          (Iio t).indicator (fun _ : ℝ => t ^ (q-2)) := by
        ext x
        simp only [heightKernel, Function.uncurry, indicator, mem_Iio]
      rw [e]
      exact (integrable_const _).indicator measurableSet_Iio
    · apply hA.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [← height_kernel_at_level he hq ht]
      apply integral_congr_ae
      filter_upwards with x
      have hpos : 0 ≤ heightKernel q t x := by
        unfold heightKernel
        split
        · exact Real.rpow_nonneg ht.1.le _
        · exact le_rfl
      exact (Real.norm_of_nonneg hpos).symm
  have hj : Integrable (fun x => ∫ t, heightKernel q t x ∂unitM) ν :=
    hK.integral_prod_right
  have eq : (fun x : ℝ => x^(q-1)) =ᵐ[ν]
      (fun x => 1 + (1-q) * ∫ t, heightKernel q t x ∂unitM) := by
    filter_upwards [hv] with x hx
    exact height_kernel_at_point hx q
  constructor
  · exact ((integrable_const (1:ℝ)).add (hj.const_mul (1-q))).congr eq.symm
  · rw [integral_congr_ae eq, integral_add (integrable_const _) (hj.const_mul _),
      integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul,
      ← integral_integral_swap hK]
    congr 2
    calc
      _ = ∫ t, (1/q) * ((q*t^(q-1))*cdfL μ t) ∂unitM := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact height_kernel_at_level he hq ht
      _ = _ := by
        rw [integral_const_mul]
        rfl

theorem moment_formula (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = 1 - t * cdfL μ t)
    (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧ P ν q = 1 - (1-q) * momR μ q := by
  refine ⟨(height_raw hv he hq).1, ?_⟩
  rw [P, (height_raw hv he hq).2, layer_R hs hq]
  field_simp
  ring

/-- Logarithmic moments, with the value at zero supplied by the positive power. -/
def logMoment (μ : Measure ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  ∫ a, a^q * (Real.log a)^n ∂μ

private theorem log_bound {a r : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hr : 0 < r) :
    ‖a^r * Real.log a‖ ≤ 1/r := by
  rcases eq_or_lt_of_le ha.1 with h|h
  · rw [← h, Real.zero_rpow hr.ne', zero_mul, norm_zero]
    positivity
  have hp := Real.rpow_pos_of_pos h r
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne', Real.log_rpow h] at hl
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    hp.le (Real.log_nonpos ha.1 ha.2)), le_div_iff₀ hr]
  linarith only [hl,hp]

private theorem uniform_log_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ a ∈ Icc (0:ℝ) 1, ∀ v ≥ r, ‖a^v * (Real.log a)^n‖ ≤ C := by
  induction n generalizing r with
  | zero =>
    refine ⟨1, fun a ha v hv => ?_⟩
    rw [pow_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.1 _)]
    exact Real.rpow_le_one ha.1 ha.2 (hr.le.trans hv)
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih (half_pos hr)
    refine ⟨(1/(r/2))*C, fun a ha v hv => ?_⟩
    have e : a^v * (Real.log a)^(n+1) =
        (a^(r/2) * Real.log a) * (a^(v-r/2) * (Real.log a)^n) := by
      have he : a^(r/2) * a^(v-r/2) = a^v := by
        rw [← Real.rpow_add' ha.1 (by linarith : r/2+(v-r/2) ≠ 0), add_sub_cancel]
      rw [pow_succ]
      linear_combination -(Real.log a)^n * Real.log a * he
    rw [e, norm_mul]
    exact mul_le_mul (log_bound ha (half_pos hr)) (hC a ha _ (by linarith))
      (norm_nonneg _) (by positivity)

theorem logMoment_integrable (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (n : ℕ) (hq : 0 < q) :
    Integrable (fun a : ℝ => a^q * (Real.log a)^n) μ := by
  obtain ⟨C,hC⟩ := uniform_log_bound n hq
  refine (integrable_const C).mono' (by fun_prop : Measurable
    (fun a : ℝ => a^q * (Real.log a)^n)).aestronglyMeasurable ?_
  filter_upwards [hs] with a ha
  exact hC a ha _ le_rfl

private theorem pow_deriv {a : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v : ℝ => a ^ v) (a^q * Real.log a) q := by
  rcases lt_or_eq_of_le ha with h | h
  · exact (Real.hasStrictDerivAt_const_rpow h q).hasDerivAt
  subst a
  rw [Real.zero_rpow hq.ne', zero_mul]
  apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
  exact (eventually_gt_nhds hq).mono (fun x hx => Real.zero_rpow hx.ne')

theorem logMoment_deriv (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (n : ℕ) (hq : 0 < q) :
    HasDerivAt (logMoment μ n) (logMoment μ (n+1) q) q := by
  obtain ⟨C,hC⟩ := uniform_log_bound (n+1) (half_pos hq)
  have hv (v : ℝ) (hv : v ∈ ball q (q/2)) : q/2 ≤ v := by
    rw [Real.ball_eq_Ioo] at hv
    linarith [hv.1]
  have m (k : ℕ) (v : ℝ) : Measurable (fun a : ℝ => a^v * (Real.log a)^k) := by
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v a : ℝ => a^v * (Real.log a)^n)
    (F' := fun v a : ℝ => a^v * (Real.log a)^(n+1)) (bound := fun _ => C)
    (half_pos hq) (Eventually.of_forall fun v => (m n v).aestronglyMeasurable)
    (logMoment_integrable hs n hq) (m (n+1) q).aestronglyMeasurable
    (hs.mono fun a ha v h => hC a ha v (hv v h)) (integrable_const C) ?_).2
  filter_upwards [hs] with a ha
  intro v h
  convert (pow_deriv ha.1 ((half_pos hq).trans_le (hv v h))).mul_const ((Real.log a)^n) using 1
  ring

theorem momR_deriv (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (momR μ) (logMoment μ 1 q) q := by
  have e : momR μ = logMoment μ 0 := by
    ext v
    simp [momR,logMoment]
  rw [e]
  exact logMoment_deriv hs 0 hq

theorem first_deriv (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = 1 - t * cdfL μ t)
    (hq : 0 < q) :
    HasDerivAt (P ν) (momR μ q - (1-q)*logMoment μ 1 q) q := by
  have h := ((((hasDerivAt_id' q).const_sub 1).mul (momR_deriv hs hq)).const_sub 1)
  have h' := h.congr_of_eventuallyEq (f₁ := P ν)
    ((eventually_gt_nhds hq).mono fun _ hv' => (moment_formula hs hv he hv').2)
  convert h' using 1
  ring

theorem second_deriv (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = 1 - t * cdfL μ t)
    (hq : 0 < q) :
    HasDerivAt (deriv (P ν)) (2*logMoment μ 1 q - (1-q)*logMoment μ 2 q) q := by
  have h := (momR_deriv hs hq).sub (((hasDerivAt_id' q).const_sub 1).mul
    (logMoment_deriv hs 1 hq))
  have h' := h.congr_of_eventuallyEq (f₁ := deriv (P ν))
    ((eventually_gt_nhds hq).mono fun _ hv' => (first_deriv hs hv he hv').deriv)
  convert h' using 1
  ring

/-- Integrability and existence of both derivatives for all positive exponents. -/
theorem line_regularity {D : ℝ → ℝ} (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hd : ConcaveOn ℝ (Icc (0:ℝ) 1) D) (h0 : D 0 = 1) (h1 : 0 ≤ D 1)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t) (hq : 0 < q) :
    Integrable (fun x : ℝ => x^(q-1)) ν ∧
    DifferentiableAt ℝ (P ν) q ∧ DifferentiableAt ℝ (deriv (P ν)) q := by
  obtain ⟨μ,hμ,hs,hm⟩ := profile_law hd h0 h1 hu
  have hl := fun t ht => (he t ht).trans (hm t ht)
  exact ⟨(moment_formula hs hv hl hq).1, (first_deriv hs hv hl hq).differentiableAt,
    (second_deriv hs hv hl hq).differentiableAt⟩

/-- The one-dimensional sign and determinant estimates, including the
ordinary two-sided derivative at q = 1. -/
theorem line_bound {D : ℝ → ℝ} (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hd : ConcaveOn ℝ (Icc (0:ℝ) 1) D) (h0 : D 0 = 1) (h1 : 0 ≤ D 1)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t) (hq : 0 < q) (hq1 : q ≤ 1) :
    0 < P ν q ∧ deriv (deriv (P ν)) q ≤ 0 ∧ 0 ≤ detAt (P ν) q := by
  obtain ⟨μ,hμ,hs,hm⟩ := profile_law hd h0 h1 hu
  have hl := fun t ht => (he t ht).trans (hm t ht)
  have hp : 0 < P ν q := by
    rw [(moment_formula hs hv hl hq).2]
    have h := mul_le_of_le_one_right (sub_nonneg.mpr hq1) (momR_mem hs hq).2
    linarith
  have hn : logMoment μ 1 q ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hs] with x hx
    rw [pow_one]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.1 _) (Real.log_nonpos hx.1 hx.2)
  have hnn : 0 ≤ logMoment μ 2 q := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1 _) (sq_nonneg _)
  have h2 : deriv (deriv (P ν)) q ≤ 0 := by
    rw [(second_deriv hs hv hl hq).deriv]
    linarith only [hn, mul_nonneg (sub_nonneg.mpr hq1) hnn]
  exact ⟨hp,h2,sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp.le h2).trans (sq_nonneg _))⟩

end Planar.Line
