import AnalyticHeight

/-! Local analytic regularity and absolute control of logarithmic moments.
Only real power series and the real analytic inverse theorem are needed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Height

variable {x p q : ℝ} {ν : Measure ℝ}

theorem log_analytic (hx : 0 < x) : AnalyticAt ℝ Real.log x := by
  let e := (LinearEquiv.smulOfNeZero ℝ ℝ x hx.ne').toContinuousLinearEquiv
  have hd : fderiv ℝ Real.exp (Real.log x) = e.toContinuousLinearMap := by
    rw [(Real.hasDerivAt_exp _).hasFDerivAt.fderiv,Real.exp_log hx]
    apply ContinuousLinearMap.ext
    intro t
    change t*x = x*t
    exact mul_comm _ _
  exact Real.expPartialHomeomorph.analyticAt_symm (i:=e) (a:=x) hx analyticAt_rexp hd

theorem weighted_integrable (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ u : ℝ, -1 < u → Integrable (fun x : ℝ => x^u) ν)
    (hp : -1 < p) (n : ℕ) :
    Integrable (fun x : ℝ => x^p * (Real.log x)^n) ν := by
  let d := (p+1)/2
  have hd : 0 < d := by unfold d; linarith
  have hi' : Integrable (term p d n) ν := by
    apply (hi (p-|d|) (by rw [abs_of_pos hd]; unfold d; linarith)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold term
      fun_prop
    · filter_upwards [hs] with x hx
      have h := term_abs p d hx
      rw [← h.tsum_eq]
      exact h.summable.le_tsum n (fun j _ => norm_nonneg _)
  refine (hi'.mul_const ((n.factorial:ℝ)/d^n)).congr (Eventually.of_forall ?_)
  intro x
  change term p d n x * ((n.factorial:ℝ)/d^n) = x^p * (Real.log x)^n
  unfold term
  field_simp

theorem uniform_majorant (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ u : ℝ, -1 < u → Integrable (fun x : ℝ => x^u) ν)
    (hp : -1 < p) (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ν ∧
      ∀ᵐ x ∂ν, ∀ t ≥ p, ‖x^t * (Real.log x)^n‖ ≤ B x := by
  refine ⟨fun x => ‖x^p * (Real.log x)^n‖,(weighted_integrable hs hi hp n).norm,?_⟩
  filter_upwards [hs] with x hx
  intro t ht
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le t),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le p)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 ht) (norm_nonneg _)

theorem analytic_shift (hs : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hi : ∀ v : ℝ, 0 < v → Integrable (fun x : ℝ => x^(v-1)) ν)
    (hq : 0 < q) :
    AnalyticAt ℝ (fun v : ℝ => ∫ x, x^(v-1) ∂ν) q := by
  have hi' (p : ℝ) (hp : -1 < p) : Integrable (fun x : ℝ => x^p) ν := by
    simpa only [add_sub_cancel_right] using hi (p+1) (by linarith)
  exact (analytic hs hi' (q-1) (show -1 < q-1 by linarith)).comp_of_eq'
    (analyticAt_id.fun_sub (analyticAt_const (v:=(1:ℝ)))) rfl

theorem positive_base {a : ℝ} (ha : 0 < a) (s : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => a^(1-x)) s := by
  simp_rw [Real.rpow_def_of_pos ha]
  exact (analyticAt_const.fun_mul (analyticAt_const.fun_sub analyticAt_id)).rexp'

end Planar.Height
