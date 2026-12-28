import RefSplit
import AnalyticHeight

/-! First and second moments of an exponential coordinate by exact
differentiation of the unit-interval Mellin integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Ref
variable {r p : ℝ}

theorem unit_moment (hp : -1 < p) : Height.moment unitM p = (p+1)⁻¹ := by
  have h₁ : 0 < p+1 := by linarith
  rw [Height.moment,unitM,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hp),
    Real.one_rpow,Real.zero_rpow h₁.ne',sub_zero,one_div]

theorem unit_moment_d (hp : -1 < p) :
    deriv (Height.moment unitM) p = -1/(p+1)^2 := by
  have he : Height.moment unitM =ᶠ[𝓝 p] (fun y:ℝ => (y+1)⁻¹) := by
    filter_upwards [lt_mem_nhds hp] with x hx
    exact unit_moment hx
  rw [he.deriv_eq]
  exact (((hasDerivAt_id' p).add_const 1).inv (by dsimp; linarith)).deriv

theorem unit_log_sq : (∫ x, (Real.log x)^2 ∂unitM) = 2 := by
  have hs : ∀ᵐ x ∂unitM, x ∈ Ioc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => ⟨hx.1,hx.2.le⟩
  have hi (u : ℝ) (hu : -1 < u) : Integrable (fun x : ℝ => x^u) unitM := by
    by_contra h
    have he := unit_moment hu
    rw [Height.moment,integral_undef h] at he
    exact (inv_pos.mpr (show 0 < u+1 by linarith)).ne he
  have he : deriv (Height.moment unitM) =ᶠ[𝓝 0] (fun y:ℝ => -1/(y+1)^2) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with x hx
    exact unit_moment_d hx
  have hd := Height.derivatives hs hi (show (-1:ℝ)<0 by norm_num) 2
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hd
  simp only [Real.rpow_zero,one_mul] at hd
  rw [← hd,he.deriv_eq]
  have hv := ((hasDerivAt_const (0:ℝ) (-1:ℝ)).div (((hasDerivAt_id' (0:ℝ)).add_const 1).pow 2)
    (by norm_num)).deriv
  rw [hv]; norm_num

theorem U_mean (r : ℝ) : (∫ x, U r x ∂unitM) = 1/r := by
  unfold U
  rw [integral_div,integral_neg,unitM,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_log]
  simp

theorem U_integrable (hr : 0 < r) : Integrable (U r) unitM := by
  by_contra h
  have he := U_mean r
  rw [integral_undef h] at he
  exact (one_div_pos.mpr hr).ne he

theorem U_second (r : ℝ) : (∫ x, U r x ^ 2 ∂unitM) = 2/r^2 := by
  simp_rw [U,div_pow,neg_sq]
  rw [integral_div,unit_log_sq]

theorem U_second_integrable (hr : 0 < r) :
    Integrable (fun x => U r x ^ 2) unitM := by
  by_contra h
  have he := U_second r
  rw [integral_undef h] at he
  exact (show 0 < 2/r^2 by positivity).ne he

end Planar.Ref
