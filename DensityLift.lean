import Geometry
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Geometry

/-! # The normalized density and the two counterexample certificates

The functional uses the positive set of the density in the ambient
Lebesgue space, including at negative exponents. -/

variable {s α : ℝ} {n : ℕ}

def density (n : ℕ) (s : ℝ) (y : X n) := (shape n y)^(1/s) / I n (1/s)

def functional (n : ℕ) (s α : ℝ) :=
  (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
    (∫ y in {y : X n | 0 < density n s y}, (density n s y)^(1-α))

theorem normalizer_pos (hn : 3 ≤ n) (hs : 0 < s) : 0 < I n (1/s) :=
  I_pos hn (by linarith [one_div_pos.mpr hs])

theorem density_nonneg (hn : 3 ≤ n) (hs : 0 < s) (y : X n) :
    0 ≤ density n s y :=
  div_nonneg (Real.rpow_nonneg (shape_nonneg n y) _) (normalizer_pos hn hs).le

theorem density_neg (n : ℕ) (s : ℝ) (y : X n) :
    density n s (-y) = density n s y := by
  simp [density, shape_neg]

theorem density_continuous (n : ℕ) (hs : 0 < s) : Continuous (density n s) :=
  ((continuous_shape n).rpow_const (fun _ => Or.inr (one_div_pos.mpr hs).le)).div_const _

theorem density_compact (n : ℕ) (hs : 0 < s) : HasCompactSupport (density n s) := by
  refine (shape_compact n).comp_left (g := fun t : ℝ => t^(1/s)/I n (1/s)) ?_
  simp only [Real.zero_rpow (one_div_pos.mpr hs).ne', zero_div]

theorem density_pos_iff (hn : 3 ≤ n) (hs : 0 < s) (y : X n) :
    0 < density n s y ↔ 0 < shape n y := by
  by_cases h : 0 < shape n y
  · exact iff_of_true (div_pos (Real.rpow_pos_of_pos h _) (normalizer_pos hn hs)) h
  have he := le_antisymm (not_lt.mp h) (shape_nonneg n y)
  simp only [density, he, Real.zero_rpow (one_div_pos.mpr hs).ne', zero_div]

theorem density_s_concave (hn : 3 ≤ n) (hs : 0 < s) :
    ConcaveOn ℝ {y | 0 < density n s y} (fun y => density n s y ^ s) := by
  have he : (fun y => density n s y ^ s) = fun y => shape n y / (I n (1/s))^s := by
    ext y
    rw [density, Real.div_rpow (Real.rpow_nonneg (shape_nonneg n y) _) (normalizer_pos hn hs).le,
      ← Real.rpow_mul (shape_nonneg n y), one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  simp_rw [he, density_pos_iff hn hs]
  refine ⟨(shape_concave n).1, ?_⟩
  intro x hx y hy a b ha hb h
  have hh := (shape_concave n).2 hx hy ha hb h
  simp only [smul_eq_mul, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hh (Real.rpow_nonneg (normalizer_pos hn hs).le _)

private theorem power_eq_shape (n : ℕ) (hs : 0 < s) (y : X n) :
    power (1/s) (shape n y) = (shape n y)^(1/s) := by
  rcases lt_or_eq_of_le (shape_nonneg n y) with h | h
  · exact if_pos h
  · rw [← h, power, if_neg (lt_irrefl _), Real.zero_rpow (one_div_pos.mpr hs).ne']

theorem density_integrable (n : ℕ) (hs : 0 < s) : Integrable (density n s) := by
  have hi := integrable_power_shape n
    (show -1 < 1/s by linarith [one_div_pos.mpr hs])
  simp_rw [power_eq_shape n hs] at hi
  exact hi.div_const _

theorem density_integral (hn : 3 ≤ n) (hs : 0 < s) :
    (∫ y, density n s y) = 1 := by
  have h : (∫ y, (shape n y)^(1/s)) = I n (1/s) := by
    rw [I, ← integral_indicator (measurableSet_lt measurable_const
      (continuous_shape n).measurable)]
    exact integral_congr_ae (Eventually.of_forall fun y => (power_eq_shape n hs y).symm)
  unfold density
  rw [integral_div, h, div_self (normalizer_pos hn hs).ne']

private theorem density_pow (hn : 3 ≤ n) (hs : 0 < s) (α : ℝ) (y : X n) :
    (density n s y)^(1-α) =
      (I n (1/s))^(α-1) * (shape n y)^((1-α)/s) := by
  rw [density, Real.div_rpow (Real.rpow_nonneg (shape_nonneg n y) _) (normalizer_pos hn hs).le,
    ← Real.rpow_mul (shape_nonneg n y), show (1/s)*(1-α) = (1-α)/s by ring,
    show α-1 = -(1-α) by ring, Real.rpow_neg (normalizer_pos hn hs).le, div_eq_mul_inv, mul_comm]

theorem density_power_integrable (hn : 3 ≤ n) (hs : 0 < s) (hα : α < 1+s) :
    IntegrableOn (fun y => (density n s y)^(1-α)) {y | 0 < density n s y} := by
  simp_rw [density_pos_iff hn hs, density_pow hn hs]
  exact (shape_integrableOn n (Cubic.exponent_lower hs hα)).const_mul _

theorem functional_eq (hn : 3 ≤ n) (hs : 0 < s) (hα : α < 1+s) :
    functional n s α = Lift.normalized n V s α := by
  unfold functional
  simp_rw [density_pos_iff hn hs, density_pow hn hs]
  rw [integral_const_mul, ← mul_assoc, Lift.normalized,
    ← I_eq n (by linarith [one_div_pos.mpr hs] : -1 < 1/s),
    ← I_eq n (Cubic.exponent_lower hs hα)]
  rfl

theorem functional_curvature (hn : 3 ≤ n) (hs : 0 < s)
    (hl : 1+19*s/20 ≤ α) (hu : α < 1+s) :
    0 < deriv (deriv (fun t => Real.log (functional n s t))) α := by
  have he : (fun t => Real.log (functional n s t)) =ᶠ[𝓝 α]
      (fun t => Real.log (Lift.normalized n V s t)) := by
    filter_upwards [gt_mem_nhds hu] with t ht
    rw [functional_eq hn hs ht]
  rw [he.deriv.deriv_eq]
  exact Lift.normalized_curvature hn V_pos hs hl hu

theorem functional_ratio (hn : 3 ≤ n) (hs : 0 < s) :
    functional n s (1-s*(-39/40)) * functional n s (1-s*(-37/40)) /
    functional n s (1-s*(-38/40))^2 = 1 + 109987/2351416^2 := by
  rw [functional_eq hn hs (by linarith : 1-s*(-39/40) < 1+s),
    functional_eq hn hs (by linarith : 1-s*(-37/40) < 1+s),
    functional_eq hn hs (by linarith : 1-s*(-38/40) < 1+s)]
  exact Lift.normalized_ratio hn V_pos hs

theorem functional_midpoint (hn : 3 ≤ n) (hs : 0 < s) :
    functional n s (1-s*(-38/40))^2 <
      functional n s (1-s*(-39/40)) * functional n s (1-s*(-37/40)) := by
  have he {t : ℝ} (ht : t < 1+s) : functional n s t =
      Cubic.scaled (6*V*s^n) (Lift.moment n V (1/s)) s t := by
    rw [functional_eq hn hs ht, Lift.normalized_eq hn V hs ht]
  rw [he (by linarith : 1-s*(-39/40) < 1+s),
    he (by linarith : 1-s*(-37/40) < 1+s),
    he (by linarith : 1-s*(-38/40) < 1+s)]
  exact Cubic.scaled_midpoint (by have := V_pos; positivity)
    (Lift.normalization_pos hn V_pos hs) hs

end Planar.Geometry
