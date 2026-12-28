import AnalyticHeightLaw
import DimensionIntegrable

/-! The dimension-free regularity assertion of Section 8. A linear
small-height bound suffices to control the full moment function, every
iterated derivative and a common majorant on half-lines in p. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Height

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ}

theorem analytic_of_tail (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Iio t) ≤ C*t) :
    AnalyticOnNhd ℝ (fun p : ℝ => ∫ x, x^p ∂ν) (Ioi (-1:ℝ)) ∧
    ∀ p : ℝ, -1 < p → ∀ n : ℕ,
      Integrable (fun x : ℝ => x^p * (Real.log x)^n) ν ∧
      iteratedDeriv n (fun u : ℝ => ∫ x, x^u ∂ν) p =
        ∫ x, x^p * (Real.log x)^n ∂ν :=
  ⟨analytic hv (fun _ hp => Dimension.height_regular hv hl hp),
    fun _ hp n => ⟨weighted_integrable hv (fun _ hu => Dimension.height_regular hv hl hu) hp n,
      derivatives hv (fun _ hu => Dimension.height_regular hv hl hu) hp n⟩⟩

theorem log_moment_analytic (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Iio t) ≤ C*t) :
    AnalyticOnNhd ℝ (fun p : ℝ => Real.log (∫ x, x^p ∂ν)) (Ioi (-1:ℝ)) := by
  intro p hp
  have hi := Dimension.height_regular hv hl hp
  have hx : ∀ᵐ x ∂ν, 0 < x^p := hv.mono (fun _ h => Real.rpow_pos_of_pos h.1 _)
  have hpos : 0 < ∫ x, x^p ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (hx.mono fun _ h => h.le) hi).mpr
    have hfull : Function.support (fun t : ℝ => t^p) =ᵐ[ν] univ := by
      filter_upwards [hx] with t ht
      exact propext ⟨fun _ => mem_univ t, fun _ => ht.ne'⟩
    rw [measure_congr hfull,measure_univ]
    exact zero_lt_one
  exact (log_analytic hpos).comp_of_eq' ((analytic_of_tail hv hl).1 p hp) rfl

theorem analytic_factor (I : Finset ℕ) (s α : ℝ) :
    AnalyticAt ℝ (fun t => ∏ j ∈ I, (1-t+(j:ℝ)*s)) α := by
  induction I using Finset.induction_on with
  | empty => simpa using (analyticAt_const (𝕜:=ℝ) (v:=(1:ℝ)) (x:=α))
  | @insert j I hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact ((analyticAt_const.fun_sub analyticAt_id).fun_add analyticAt_const).fun_mul ih

theorem analytic_product_of_tail (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Iio t) ≤ C*t)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M) (A : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (fun α : ℝ =>
      (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
        (M^(1-α) * (A * (∫ x, x^((1-α)/s) ∂ν)))) (Iio (1+s)) := by
  intro α hα
  have hp : -1 < (1-α)/s := (lt_div_iff₀ hs).mpr (by
    change α < 1+s at hα
    linarith)
  have he : AnalyticAt ℝ (fun t => (1-t)/s) α :=
    (analyticAt_const.fun_sub analyticAt_id).fun_div analyticAt_const hs.ne'
  have hm := ((analytic_of_tail hv hl).1 _ hp).comp_of_eq' he rfl
  exact (analytic_factor _ _ _).fun_mul ((positive_base hM α).fun_mul
    (analyticAt_const.fun_mul hm))

end Planar.Height
