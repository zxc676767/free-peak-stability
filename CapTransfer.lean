import CapDensity
import LogConcavity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transfer the sign of the determinant of the finite series back to
the second derivative of the logarithm of the original functional. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Cap

variable {n : ℕ} {c s α p : ℝ}

theorem normalized_positive (n : ℕ) (hc : 0 < c) (hp : -1 < p) : 0 < P n c p := by
  have hf : 0 < falling n p := by
    rw [falling_product]
    apply Finset.prod_pos
    intro i hi
    have hj : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    linarith
  have hh := mul_pos hf (radial_pos n hc hp)
  rw [radial_formula n c hp] at hh
  exact pos_of_mul_pos_right hh (by positivity)

private theorem smooth_series (n : ℕ) (c : ℝ) : ContDiff ℝ 2 (P n c) := by
  unfold P coeff
  refine ContDiff.sum ?_
  intro j _
  refine ContDiff.mul (ContDiff.div_const ?_ _) contDiff_const
  exact contDiff_prod (fun _ _ => (contDiff_id.add contDiff_const).sub contDiff_const)

theorem functional_log (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (ha : α < 1+s) :
    Real.log (functional n c s α) = Real.log ((n.factorial:ℝ)*V n*s^n) +
      (α-1)*Real.log (I n c (1/s)) + Real.log (P n c ((1-α)/s)) := by
  have hp := normalized_positive n hc (Cubic.exponent_lower hs ha)
  have hz := normalizer_pos hn hc hs
  have hz' := Real.rpow_pos_of_pos hz (α-1)
  have hC : 0 < (n.factorial:ℝ)*V n*s^n := by
    have := V_pos n
    positivity
  rw [functional_closed hn hc hs ha,Real.log_mul (mul_pos hC hz').ne' hp.ne',
    Real.log_mul hC.ne' hz'.ne',Real.log_rpow hz]

theorem functional_log_slope (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (ha : α < 1+s) :
    deriv (fun t => Real.log (functional n c s t)) α =
    Real.log (I n c (1/s)) + deriv (fun v => Real.log (P n c v)) ((1-α)/s) * (-1/s) := by
  have hp := normalized_positive n hc (Cubic.exponent_lower hs ha)
  have he : (fun t => Real.log (functional n c s t)) =ᶠ[𝓝 α] fun t =>
      Real.log ((n.factorial:ℝ)*V n*s^n) + (t-1)*Real.log (I n c (1/s)) +
      Real.log (P n c ((1-t)/s)) := by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact functional_log hn hc hs ht
  have h₀ := (((hasDerivAt_id' α).sub_const 1).mul_const
    (Real.log (I n c (1/s)))).const_add (Real.log ((n.factorial:ℝ)*V n*s^n))
  have h₁ := (((smooth_series n c).differentiable (by norm_num)) ((1-α)/s)).hasDerivAt.log hp.ne'
  have h₂ := ((hasDerivAt_id' α).const_sub 1).div_const s
  rw [he.deriv_eq, h₁.deriv]
  simpa only [one_mul, Function.comp_def] using (h₀.add (h₁.comp α h₂)).deriv

theorem functional_log_second (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (ha : α < 1+s) :
    deriv (deriv (fun t => Real.log (functional n c s t))) α =
      (-Delta.detAt (P n c) ((1-α)/s) / (P n c ((1-α)/s))^2) * (-1/s)^2 := by
  have hp := normalized_positive n hc (Cubic.exponent_lower hs ha)
  have he : deriv (fun t => Real.log (functional n c s t)) =ᶠ[𝓝 α] fun t =>
      Real.log (I n c (1/s)) + deriv (fun v => Real.log (P n c v)) ((1-t)/s) * (-1/s) := by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact functional_log_slope hn hc hs ht
  have hd := ((hasDerivAt_id' α).const_sub 1).div_const s
  have h1 := (smooth_series n c).differentiable (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv (P n c)) := (contDiff_succ_iff_deriv (n:=1) |>.mp (smooth_series n c)).2.2
  have hj := log_second (f:=P n c) (Eventually.of_forall h1)
    (h2.differentiable le_rfl _) hp
  have hk := ((((hj.comp α hd).mul_const (-1/s)).const_add (Real.log (I n c (1/s)))))
  rw [(hk.congr_of_eventuallyEq he).deriv,mul_assoc,← sq]

theorem curvature_of_det (hn : 1 ≤ n) (hc : 0 < c) (hs : 0 < s) (ha : α < 1+s)
    (h : Delta.detAt (P n c) ((1-α)/s) < 0) :
    0 < deriv (deriv (fun t => Real.log (functional n c s t))) α := by
  rw [functional_log_second hn hc hs ha]
  exact mul_pos (div_pos (neg_pos.mpr h)
    (pow_pos (normalized_positive n hc (Cubic.exponent_lower hs ha)) _))
    (sq_pos_of_ne_zero (div_ne_zero (by norm_num) hs.ne'))

/-- The precise positive-curvature test in dimension n at a prescribed
exponent, with all geometric and analytic requirements on the density. -/
theorem witness_of_det (hn : 1 ≤ n) (hs : 0 < s) (ha : α < 1+s)
    (h : ∃ c > 0, Delta.detAt (P n c) ((1-α)/s) < 0) :
    ∃ c > 0, Module.finrank ℝ (X n) = n ∧
      (∀ y, 0 ≤ density n c s y) ∧ Integrable (density n c s) ∧
      (∫ y, density n c s y) = 1 ∧ Continuous (density n c s) ∧
      HasCompactSupport (density n c s) ∧ (∀ y, density n c s (-y) = density n c s y) ∧
      ConcaveOn ℝ {y | 0 < density n c s y} (fun y => density n c s y ^ s) ∧
      (∀ a < 1+s, 0 < functional n c s a) ∧
      0 < deriv (deriv (fun t => Real.log (functional n c s t))) α := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨c,hc,by simp [X],density_nonneg hn hc hs,density_integrable hn hc hs,
    density_integral hn hc hs,density_continuous n c hs,density_compact n c hs,
    density_neg n c s,density_s_concave hn hc hs,fun _ ht => functional_pos hn hc hs ht,
    curvature_of_det hn hc hs ha hd⟩

end Planar.Cap
