import Shared
import Cubic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
namespace Planar.Lift

/-! The explicit lift of Theorem 8.1. Here k = n - 3 and the volume on
Fin k → ℝ is the product of the one-dimensional Lebesgue measures.
All power integrals are restricted to the positive set. -/

variable {a r : ℝ}

/-- One additional coordinate raises the exponent and produces a reciprocal
factor. This is valid even for a negative, integrable boundary exponent. -/
theorem one_coordinate (ha : 0 < a) (hr : -1 < r) :
    (∫ u in {u : ℝ | 2 * |u| < a}, (a - 2 * |u|)^r) = a^(r+1)/(r+1) := by
  let f := fun u : ℝ => (a - 2 * |u|)^r
  have hr1 : 0 < r + 1 := by linarith
  have pos : (∫ u in (0:ℝ)..a/2, f u) = 2⁻¹ * (a^(r+1)/(r+1)) := by
    calc
      _ = ∫ u in (0:ℝ)..a/2, (a - 2 * u)^r := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (half_pos ha).le]
        intro u hu
        dsimp [f]
        rw [abs_of_nonneg hu.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_mul (fun x : ℝ => x ^ r)
          (by norm_num : (2:ℝ) ≠ 0) a, smul_eq_mul, show a-2*(a/2) = 0 by ring,
          mul_zero, sub_zero, integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne', sub_zero]
  have neg : (∫ u in -(a/2)..(0:ℝ), f u) = 2⁻¹ * (a^(r+1)/(r+1)) := by
    rw [← pos, ← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg f, neg_zero]
    simp [f]
  have hn : (2:ℝ)⁻¹ * (a^(r+1)/(r+1)) ≠ 0 := by positivity
  have i₁ : IntervalIntegrable f volume (-(a/2)) 0 := by
    by_contra h
    exact hn (neg.symm.trans (intervalIntegral.integral_undef h))
  have i₂ : IntervalIntegrable f volume 0 (a/2) := by
    by_contra h
    exact hn (pos.symm.trans (intervalIntegral.integral_undef h))
  have hs : {u : ℝ | 2 * |u| < a} = Ioo (-(a/2)) (a/2) := by
    ext u
    change 2 * |u| < a ↔ _
    rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0:ℝ) < 2), abs_lt]
    rfl
  rw [hs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (show -(a/2) ≤ a/2 by linarith), ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    neg, pos]
  ring

private def powPos (r t : ℝ) : ℝ := if 0 < t then t^r else 0

private lemma powPos_nonneg (r t : ℝ) : 0 ≤ powPos r t := by
  unfold powPos
  split
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

private lemma slice_int (a : ℝ) (hr : -1 < r) :
    Integrable (fun u : ℝ => powPos r (a - 2 * |u|)) ∧
    (∫ u : ℝ, powPos r (a - 2 * |u|)) = powPos (r+1) a / (r+1) := by
  by_cases ha : 0 < a
  · have h : (∫ u : ℝ, powPos r (a - 2 * |u|)) = a^(r+1)/(r+1) := by
      rw [← one_coordinate ha hr, ← integral_indicator
        (show MeasurableSet {u : ℝ | 2 * |u| < a} from
          measurableSet_lt (by fun_prop) measurable_const)]
      apply integral_congr_ae
      filter_upwards with u
      simp only [powPos, sub_pos, indicator, mem_setOf_eq]
    refine ⟨?_, by rw [h, powPos, if_pos ha]⟩
    refine Classical.byContradiction fun hh => ?_
    have h1 : 0 < r+1 := by linarith
    exact (show a^(r+1)/(r+1) ≠ 0 by positivity) (h.symm.trans (integral_undef hh))
  · have hz : (fun u : ℝ => powPos r (a - 2 * |u|)) = fun _ => 0 := by
      ext u
      exact if_neg (by linarith [abs_nonneg u] : ¬ (0:ℝ) < a - 2 * |u|)
    rw [hz, integral_zero, powPos, if_neg ha, zero_div]
    exact ⟨integrable_zero _ _ _, rfl⟩

def b {k : ℕ} (z : Fin k → ℝ) : ℝ := 1 - 2 * ∑ i, |z i|

private lemma meas_b {k : ℕ} : Measurable (@b k) := by
  unfold b
  fun_prop

private lemma meas_powPos (r : ℝ) : Measurable (powPos r) := by
  unfold powPos
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const _) measurable_const

/-- The zero-dimensional base case and all Fubini steps are included in
the induction. In particular the integral is genuinely finite. -/
private theorem product_int (k : ℕ) (hr : -1 < r) :
    Integrable (fun z : Fin k → ℝ => powPos r (b z)) ∧
    (∫ z : Fin k → ℝ, powPos r (b z)) =
      1 / ∏ i ∈ Finset.range k, (r + 1 + (i : ℝ)) := by
  induction k generalizing r with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) 0
    rw [hvol, integral_dirac]
    exact ⟨integrable_dirac, by simp [powPos, b]⟩
  | succ k ih =>
    obtain ⟨hi, he⟩ := ih (r := r+1) (by linarith)
    let e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k+1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    have hem : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
    have hsplit (u : ℝ) (z : Fin k → ℝ) : b (e (u,z)) = b z - 2 * |u| := by
      unfold b
      rw [Fin.sum_univ_succAbove _ 0]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      ring
    let f := fun y : ℝ × (Fin k → ℝ) => powPos r (b (e y))
    have hm : Measurable f := (meas_powPos r).comp (meas_b.comp e.measurable)
    have hslice (z : Fin k → ℝ) :
        Integrable (fun u : ℝ => f (u,z)) ∧
        (∫ u : ℝ, f (u,z)) = powPos (r+1) (b z) / (r+1) := by
      simp only [f, hsplit]
      exact slice_int (b z) hr
    have hfi : Integrable f (volume.prod volume) := by
      apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      refine ⟨Filter.Eventually.of_forall fun z => (hslice z).1, ?_⟩
      apply (hi.div_const (r+1)).congr
      filter_upwards with z
      rw [← (hslice z).2]
      apply integral_congr_ae
      filter_upwards with u
      exact (Real.norm_of_nonneg (powPos_nonneg _ _)).symm
    refine ⟨(hem.integrable_comp_emb e.measurableEmbedding).mp hfi, ?_⟩
    rw [← hem.integral_comp' (fun z => powPos r (b z)), integral_prod_symm f hfi]
    calc
      _ = ∫ z : Fin k → ℝ, powPos (r+1) (b z) / (r+1) := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hslice z).2)
      _ = _ := by
        rw [integral_div, he, Finset.prod_range_succ', div_div]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
        simp_rw [show ∀ i : ℕ, r+1+1+(i:ℝ) = r+1+((i:ℝ)+1) from fun i => by ring]

/-- The integral of b^(p+3) is finite on its positive domain. -/
theorem b_integrable {p : ℝ} (hp : -1 < p) (k : ℕ) :
    IntegrableOn (fun z : Fin k → ℝ => b z ^ (p+3)) {z | 0 < b z} := by
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const meas_b)]
  exact (product_int k (r := p+3) (by linarith)).1

/-- The exact factor for lifting a three-dimensional section to dimension n.
For n=3 this is the Lebesgue integral in zero dimensions, equal to one. -/
theorem b_integral {p : ℝ} (hp : -1 < p) {n : ℕ} (hn : 3 ≤ n) :
    (∫ z in {z : Fin (n-3) → ℝ | 0 < b z}, b z ^ (p+3)) =
      1 / ∏ j ∈ Finset.Icc 4 n, (p + (j : ℝ)) := by
  rw [← integral_indicator (measurableSet_lt measurable_const meas_b)]
  have he := (product_int (n-3) (r := p+3) (by linarith)).2
  rw [← Nat.Ico_succ_right, Finset.prod_Ico_eq_prod_range,
    show n.succ - 4 = n - 3 by omega]
  convert he using 2
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

/-- After reducing the 3-dimensional section to the radial integral, the
new factors in the normalization cancel exactly against the new volume. -/
theorem normalized_lift {p : ℝ} (hp : -1 < p) {n : ℕ} (hn : 3 ≤ n) :
    (∏ j ∈ Finset.Icc 1 n, (p + (j : ℝ))) * Cubic.radial p *
      (∫ z in {z : Fin (n-3) → ℝ | 0 < b z}, b z ^ (p+3)) = 6 * Cubic.P p := by
  have hprod : (∏ j ∈ Finset.Icc 1 n, (p + (j : ℝ))) =
      (p+1)*(p+2)*(p+3) * ∏ j ∈ Finset.Icc 4 n, (p + (j : ℝ)) := by
    rw [← Nat.Ico_succ_right, ← Finset.prod_Ico_consecutive _
      (by decide : 1 ≤ 4) (by omega : 4 ≤ n.succ), Nat.Ico_succ_right 4]
    congr 1
    norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]
  have hpos : 0 < ∏ j ∈ Finset.Icc 4 n, (p + (j : ℝ)) := by
    apply Finset.prod_pos
    intro j hj
    have hj' : (4:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    linarith
  rw [b_integral hp hn, hprod, ← Cubic.radial_eval hp]
  field_simp
  ring

/-! V denotes the volume of the unit three-ball. The following moments
are defined after the radial and section changes of variables. -/

def moment (n : ℕ) (V p : ℝ) :=
  V * Cubic.radial p * (∫ z in {z : Fin (n-3) → ℝ | 0 < b z}, b z ^ (p+3))

def normalized (n : ℕ) (V s α : ℝ) :=
  (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
    (moment n V (1/s))^(α-1) * moment n V ((1-α)/s)

variable {n : ℕ} {V s α p : ℝ}

theorem moment_pos (hn : 3 ≤ n) (hV : 0 < V) (hp : -1 < p) :
    0 < moment n V p := by
  rw [moment, b_integral hp hn]
  apply mul_pos (mul_pos hV (Cubic.radial_pos hp))
  apply one_div_pos.mpr
  apply Finset.prod_pos
  intro j hj
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  linarith

theorem normalization_pos (hn : 3 ≤ n) (hV : 0 < V) (hs : 0 < s) :
    0 < moment n V (1/s) :=
  moment_pos hn hV (by linarith [one_div_pos.mpr hs])

theorem normalized_eq (hn : 3 ≤ n) (V : ℝ) (hs : 0 < s) (hα : α < 1+s) :
    normalized n V s α = Cubic.scaled (6*V*s^n) (moment n V (1/s)) s α := by
  have hp := Cubic.exponent_lower hs hα
  have eq : (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) =
      s^n * ∏ j ∈ Finset.Icc 1 n, ((1-α)/s+(j:ℝ)) := by
    have h (j : ℕ) : 1-α+(j:ℝ)*s = s * ((1-α)/s+(j:ℝ)) := by
      field_simp
    simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [normalized, eq, Cubic.scaled, moment.eq_def n V ((1-α)/s)]
  linear_combination (V*s^n*(moment n V (1/s))^(α-1)) * normalized_lift hp hn

open Filter
open scoped Topology

theorem normalized_curvature (hn : 3 ≤ n) (hV : 0 < V) (hs : 0 < s)
    (hl : 1+19*s/20 ≤ α) (hu : α < 1+s) :
    0 < deriv (deriv (fun t => Real.log (normalized n V s t))) α := by
  have he : (fun t => Real.log (normalized n V s t)) =ᶠ[𝓝 α]
      (fun t => Real.log (Cubic.scaled (6*V*s^n) (moment n V (1/s)) s t)) := by
    filter_upwards [gt_mem_nhds hu] with t ht
    rw [normalized_eq hn V hs ht]
  rw [he.deriv.deriv_eq]
  exact Cubic.scaled_curvature (by positivity) (normalization_pos hn hV hs) hs hl hu

theorem normalized_ratio (hn : 3 ≤ n) (hV : 0 < V) (hs : 0 < s) :
    normalized n V s (1-s*(-39/40)) * normalized n V s (1-s*(-37/40)) /
    normalized n V s (1-s*(-38/40))^2 = 1 + 109987/2351416^2 := by
  rw [normalized_eq hn V hs (by linarith : 1-s*(-39/40) < 1+s),
    normalized_eq hn V hs (by linarith : 1-s*(-37/40) < 1+s),
    normalized_eq hn V hs (by linarith : 1-s*(-38/40) < 1+s)]
  exact Cubic.scaled_ratio (by positivity) (normalization_pos hn hV hs) hs

end Planar.Lift
