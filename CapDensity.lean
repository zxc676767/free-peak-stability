import CapGeometry
import CapPolynomial

/-! The original probability density and functional for an arbitrary
Euclidean cap. The exponent varies while the cap and its normalization
remain fixed. -/
noncomputable section
open MeasureTheory Set Filter
open Planar.Geometry (power)
open scoped Topology
namespace Planar.Cap

variable {n : ℕ} {c s α : ℝ}

def density (n : ℕ) (c s : ℝ) (y : X n) := (shape n c y)^(1/s) / I n c (1/s)

def functional (n : ℕ) (c s α : ℝ) :=
  (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
    (∫ y in {y : X n | 0 < density n c s y}, (density n c s y)^(1-α))

theorem normalizer_pos (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) : 0 < I n c (1/s) :=
  I_pos hn hc (by linarith [one_div_pos.mpr hs])

theorem density_nonneg (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (y : X n) :
    0 ≤ density n c s y :=
  div_nonneg (Real.rpow_nonneg (shape_nonneg n c y) _) (normalizer_pos hn hc hs).le

theorem density_neg (n : ℕ) (c : ℝ) (s : ℝ) (y : X n) :
    density n c s (-y) = density n c s y := by
  simp [density, shape_neg]

theorem density_continuous (n : ℕ) (c : ℝ) (hs : 0 < s) : Continuous (density n c s) :=
  ((continuous_shape n c).rpow_const (fun _ => Or.inr (one_div_pos.mpr hs).le)).div_const _

theorem density_compact (n : ℕ) (c : ℝ) (hs : 0 < s) : HasCompactSupport (density n c s) := by
  refine (shape_compact n c).comp_left (g := fun t : ℝ => t^(1/s)/I n c (1/s)) ?_
  simp only [Real.zero_rpow (one_div_pos.mpr hs).ne', zero_div]

theorem density_pos_iff (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (y : X n) :
    0 < density n c s y ↔ 0 < shape n c y := by
  by_cases h : 0 < shape n c y
  · exact iff_of_true (div_pos (Real.rpow_pos_of_pos h _) (normalizer_pos hn hc hs)) h
  have he := le_antisymm (not_lt.mp h) (shape_nonneg n c y)
  simp only [density, he, Real.zero_rpow (one_div_pos.mpr hs).ne', zero_div]

theorem density_s_concave (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) :
    ConcaveOn ℝ {y | 0 < density n c s y} (fun y => density n c s y ^ s) := by
  have he : (fun y => density n c s y ^ s) = fun y => shape n c y / (I n c (1/s))^s := by
    ext y
    rw [density, Real.div_rpow (Real.rpow_nonneg (shape_nonneg n c y) _) (normalizer_pos hn hc hs).le,
      ← Real.rpow_mul (shape_nonneg n c y), one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  simp_rw [he, density_pos_iff hn hc hs]
  refine ⟨(shape_concave n c).1, ?_⟩
  intro x hx y hy a b ha hb h
  have hh := (shape_concave n c).2 hx hy ha hb h
  simp only [smul_eq_mul, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hh (Real.rpow_nonneg (normalizer_pos hn hc hs).le _)

private theorem power_eq_shape (n : ℕ) (c : ℝ) (hs : 0 < s) (y : X n) :
    power (1/s) (shape n c y) = (shape n c y)^(1/s) := by
  rcases lt_or_eq_of_le (shape_nonneg n c y) with h | h
  · exact if_pos h
  · rw [← h, power, if_neg (lt_irrefl _), Real.zero_rpow (one_div_pos.mpr hs).ne']

theorem density_integrable (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) : Integrable (density n c s) := by
  have hi := integrable_power_shape hn hc
    (show -1 < 1/s by linarith [one_div_pos.mpr hs])
  simp_rw [power_eq_shape n c hs] at hi
  exact hi.div_const _

theorem density_integral (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) :
    (∫ y, density n c s y) = 1 := by
  have h : (∫ y, (shape n c y)^(1/s)) = I n c (1/s) := by
    rw [I, ← integral_indicator (measurableSet_lt measurable_const
      (continuous_shape n c).measurable)]
    exact integral_congr_ae (Eventually.of_forall fun y => (power_eq_shape n c hs y).symm)
  unfold density
  rw [integral_div, h, div_self (normalizer_pos hn hc hs).ne']

private theorem density_pow (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (α : ℝ) (y : X n) :
    (density n c s y)^(1-α) =
      (I n c (1/s))^(α-1) * (shape n c y)^((1-α)/s) := by
  rw [density, Real.div_rpow (Real.rpow_nonneg (shape_nonneg n c y) _) (normalizer_pos hn hc hs).le,
    ← Real.rpow_mul (shape_nonneg n c y), show (1/s)*(1-α) = (1-α)/s by ring,
    show α-1 = -(1-α) by ring, Real.rpow_neg (normalizer_pos hn hc hs).le, div_eq_mul_inv, mul_comm]

theorem density_power_integrable (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (hα : α < 1+s) :
    IntegrableOn (fun y => (density n c s y)^(1-α)) {y | 0 < density n c s y} := by
  simp_rw [density_pos_iff hn hc hs, density_pow hn hc hs]
  exact (shape_integrableOn hn hc (Cubic.exponent_lower hs hα)).const_mul _

theorem functional_closed (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (hα : α < 1+s) :
    functional n c s α = (n.factorial:ℝ)*V n*s^n * (I n c (1/s))^(α-1) * P n c ((1-α)/s) := by
  have hp := Cubic.exponent_lower hs hα
  have eq : (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) =
      s^n * ∏ j ∈ Finset.Icc 1 n, ((1-α)/s+(j:ℝ)) := by
    have h (j : ℕ) : 1-α+(j:ℝ)*s = s * ((1-α)/s+(j:ℝ)) := by
      field_simp
    simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  unfold functional
  simp_rw [density_pos_iff hn hc hs,density_pow hn hc hs]
  rw [integral_const_mul,eq,← falling_product]
  change s^n * falling n ((1-α)/s) * ((I n c (1/s))^(α-1) * I n c ((1-α)/s)) = _
  rw [I_eq hn hc hp]
  linear_combination (V n*s^n*(I n c (1/s))^(α-1)) * radial_formula n c hp

theorem functional_pos (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (hα : α < 1+s) :
    0 < functional n c s α := by
  have hp := Cubic.exponent_lower hs hα
  unfold functional
  simp_rw [density_pos_iff hn hc hs,density_pow hn hc hs]
  rw [integral_const_mul]
  refine mul_pos (Finset.prod_pos ?_) (mul_pos
    (Real.rpow_pos_of_pos (normalizer_pos hn hc hs) _) (I_pos hn hc hp))
  intro i hi
  have hj : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  linarith only [hα,mul_le_mul_of_nonneg_right hj hs.le]

end Planar.Cap
