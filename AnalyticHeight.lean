import Shared
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Real power series for the height moment on the entire open strip.
For increments |h| < p+1, the *sum* of the absolute values of the
integrand series is exactly x^(p-|h|) almost everywhere. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Planar.Height

def moment (ν : Measure ℝ) (p : ℝ) := ∫ x, x^p ∂ν
def term (p h : ℝ) (n : ℕ) (x : ℝ) :=
  x^p * (Real.log x)^n / (n.factorial : ℝ) * h^n
def coeff (ν : Measure ℝ) (p : ℝ) (n : ℕ) :=
  (∫ x, x^p * (Real.log x)^n ∂ν) / (n.factorial : ℝ)

variable {x p h : ℝ} {ν : Measure ℝ}

theorem term_exp (p h : ℝ) (hx : 0 < x) :
    HasSum (fun n => term p h n x) (x^(p+h)) := by
  rw [Real.rpow_add hx, Real.rpow_def_of_pos hx h, Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp ℝ (Real.log x * h)).mul_left (x^p)).congr_fun ?_
  intro n
  rw [term,mul_pow]
  ring

theorem term_abs (p h : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasSum (fun n => ‖term p h n x‖) (x^(p-|h|)) := by
  rw [sub_eq_add_neg]
  refine (term_exp p (-|h|) hx.1).congr_fun ?_
  intro n
  rw [term,term,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx.1.le _),abs_pow,abs_of_nonpos
      (Real.log_nonpos hx.1.le hx.2),abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial),
    abs_pow,neg_pow,neg_pow]
  ring

theorem moment_series (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : Integrable (fun x : ℝ => x^(p-|h|)) ν) :
    HasSum (fun n => coeff ν p n * h^n) (moment ν (p+h)) := by
  have hi' : Integrable (fun x => ∑' n, ‖term p h n x‖) ν :=
    hi.congr (hs.mono fun _ hx => (term_abs p h hx).tsum_eq.symm)
  have hm (n : ℕ) : AEStronglyMeasurable (term p h n) ν := by
    apply Measurable.aestronglyMeasurable
    unfold term
    fun_prop
  have k := hasSum_integral_of_dominated_convergence (F:=term p h)
    (f:=fun x : ℝ => x^(p+h)) (fun n x => ‖term p h n x‖) hm
    (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (hs.mono fun _ hx => (term_abs p h hx).summable) hi'
    (hs.mono fun _ hx => term_exp p h hx.1)
  apply k.congr_fun
  intro n
  unfold term coeff
  rw [integral_mul_const,integral_div]

theorem powerSeries (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ u : ℝ, -1 < u → Integrable (fun x : ℝ => x^u) ν)
    (hp : -1 < p) :
    HasFPowerSeriesAt (moment ν) (FormalMultilinearSeries.ofScalars ℝ (coeff ν p)) p := by
  let d : ℝ≥0 := ⟨(p+1)/2,by linarith⟩
  have hd : 0 < (d:ℝ) := by change (0:ℝ) < (p+1)/2; linarith
  have hd' : -1 < p-(d:ℝ) := by change (-1:ℝ) < p-(p+1)/2; linarith
  refine ⟨(d:ℝ≥0∞),?_,ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hd),?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    have h := (moment_series (p:=p) (h:=d) hs (hi _ (by rwa [abs_of_pos hd]))).summable.norm
    simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,Real.norm_of_nonneg hd.le] using h
  · intro h hh
    rw [EMetric.mem_ball,edist_dist,ENNReal.coe_nnreal_eq,ENNReal.ofReal_lt_ofReal_iff hd,
      dist_zero_right,Real.norm_eq_abs] at hh
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
      moment_series (p:=p) (h:=h) hs (hi _ (by linarith only [hd',hh]))

theorem analytic (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ u : ℝ, -1 < u → Integrable (fun x : ℝ => x^u) ν) :
    AnalyticOnNhd ℝ (moment ν) (Ioi (-1:ℝ)) :=
  fun _ hp => (powerSeries hs hi hp).analyticAt

theorem derivatives (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ u : ℝ, -1 < u → Integrable (fun x : ℝ => x^u) ν)
    (hp : -1 < p) (n : ℕ) :
    iteratedDeriv n (moment ν) p = ∫ x, x^p * (Real.log x)^n ∂ν := by
  have ha := powerSeries hs hi hp
  have h := (ha.analyticAt.hasFPowerSeriesAt).eq_formalMultilinearSeries ha
  have he := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ h) n
  exact (div_left_inj' (by positivity : (n.factorial:ℝ) ≠ 0)).mp he

end Planar.Height
