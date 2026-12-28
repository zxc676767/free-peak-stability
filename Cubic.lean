import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Theorem 8.1, the scalar radial formula in dimension three.
The input is the one-dimensional integral after radial reduction.
The geometric change of variables is separate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Cubic

def P (p : ℝ) := ((p+1)^3+9*(p+1)^2+44*(p+1)+108)/48

def radial (p : ℝ) := (1/2:ℝ)^3+3*(∫ t in (0:ℝ)..1, (1-t)^p*(t+1/2)^2)

variable {p : ℝ}

theorem radial_integrable (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => (1-t)^p*(t+1/2)^2) volume 0 1 := by
  have hi : IntervalIntegrable (fun t : ℝ => t^p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hj : IntervalIntegrable (fun t : ℝ => (1-t)^p) volume 0 1 := by
    simpa only [sub_self,sub_zero] using (hi.comp_sub_left 1).symm
  exact hj.mul_continuousOn ((continuous_id.add continuous_const).pow 2).continuousOn

private theorem monomial (hp : -1 < p) : (∫ t in (0:ℝ)..1, t^p) = 1/(p+1) := by
  rw [integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith : p+1 ≠ 0),
    sub_zero]

theorem shell_eval (hp : -1 < p) :
    (∫ t in (0:ℝ)..1, (1-t)^p*(t+1/2)^2) =
    (9/4)*(1/(p+1)) - 3*(1/(p+2)) + 1/(p+3) := by
  have h1 : -1 < p+1 := by linarith
  have h2 : -1 < p+2 := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t^p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hj : IntervalIntegrable (fun t : ℝ => t^(p+1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h1
  have hk : IntervalIntegrable (fun t : ℝ => t^(p+2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h2
  calc
    _ = ∫ t in (0:ℝ)..1, t^p*((1-t)+1/2)^2 := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
        (fun t : ℝ => (1-t)^p*(t+1/2)^2) 1
      simpa only [sub_sub_cancel,sub_self,sub_zero] using h.symm
    _ = ∫ t in (0:ℝ)..1, (9/4)*t^p-3*t^(p+1)+t^(p+2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change t^p*((1-t)+1/2)^2 = (9/4)*t^p-3*t^(p+1)+t^(p+2)
      rw [show p+2 = p+1+1 by ring,
        Real.rpow_add_one' ht.1 (by linarith : p+1+1 ≠ 0),
        Real.rpow_add_one' ht.1 (by linarith : p+1 ≠ 0)]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi.const_mul _).sub (hj.const_mul _)) hk,
        intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        monomial hp, monomial h1, monomial h2]
      ring

/-- The first summand of radial is the plateau volume in units of the unit ball. -/
theorem radial_eval (hp : -1 < p) : (p+1)*(p+2)*(p+3)/6 * radial p = P p := by
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  have h3 : 0 < p+3 := by linarith
  rw [radial, shell_eval hp, P]
  field_simp
  ring

theorem P_pos (hp : -1 < p) : 0 < P p := by
  have h1 : 0 < p+1 := by linarith
  unfold P
  positivity

theorem radial_pos (hp : -1 < p) : 0 < radial p := by
  have h := P_pos hp
  rw [← radial_eval hp] at h
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  have h3 : 0 < p+3 := by linarith
  exact pos_of_mul_pos_right h (by positivity)

def P' (p : ℝ) := (3*(p+1)^2+18*(p+1)+44)/48
def P'' (p : ℝ) := (6*(p+1)+18)/48

theorem dP (p : ℝ) : HasDerivAt P (P' p) p := by
  have h := (hasDerivAt_id' p).add_const (1:ℝ)
  have k := ((h.pow 3).add ((h.pow 2).const_mul (9:ℝ))).add (h.const_mul (44:ℝ))
  convert (k.add_const (108:ℝ)).div_const 48 using 1
  unfold P'
  norm_num
  ring

theorem ddP (p : ℝ) : HasDerivAt P' (P'' p) p := by
  have h := (hasDerivAt_id' p).add_const (1:ℝ)
  have k := ((h.pow 2).const_mul (3:ℝ)).add (h.const_mul (18:ℝ))
  convert (k.add_const (44:ℝ)).div_const 48 using 1
  unfold P''
  norm_num
  ring

theorem deriv_P : deriv P = P' := funext fun x => (dP x).deriv

theorem deriv2_P : deriv (deriv P) = P'' := by
  rw [deriv_P]
  exact funext fun x => (ddP x).deriv

theorem exact_jet :
    P (-19/20) = 293927/128000 ∧ deriv P (-19/20) = 17963/19200 ∧
    deriv (deriv P) (-19/20) = 61/160 := by
  rw [deriv2_P, deriv_P]
  norm_num [P,P',P'']

theorem certificate :
    P (-19/20) * deriv (deriv P) (-19/20) - (deriv P (-19/20))^2 =
    62477/368640000 := by
  rw [exact_jet.1, exact_jet.2.2, exact_jet.2.1]
  norm_num

theorem quartic (p : ℝ) :
    48^2 * (P p * deriv (deriv P) p - (deriv P p)^2) =
    8-144*(p+1)-162*(p+1)^2-36*(p+1)^3-3*(p+1)^4 := by
  rw [deriv2_P, deriv_P, P, P', P'']
  ring

theorem det_pos (hp : -1 < p) (hu : p ≤ -19/20) :
    0 < P p * deriv (deriv P) p - (deriv P p)^2 := by
  have h1 : 0 ≤ p+1 := by linarith
  have h2 : p+1 ≤ 1/20 := by linarith
  linarith only [quartic p, h2, pow_le_pow_left₀ h1 h2 2, pow_le_pow_left₀ h1 h2 3,
    pow_le_pow_left₀ h1 h2 4]

theorem midpoint_values :
    1024000 * P (-39/40) = 2327587 ∧ 1024000 * P (-38/40) = 2351416 ∧
    1024000 * P (-37/40) = 2375489 := by norm_num [P]

theorem midpoint_gap :
    1024000^2 * (P (-39/40) * P (-37/40) - P (-38/40)^2) = 109987 := by
  norm_num [P]

theorem midpoint : P (-38/40)^2 < P (-39/40) * P (-37/40) := by
  linarith only [midpoint_gap]


theorem log_jet (hp : -1 < p) :
    HasDerivAt (deriv (fun t => Real.log (P t)))
      ((P p * deriv (deriv P) p - (deriv P p)^2) / (P p)^2) p := by
  have he : deriv (fun t => Real.log (P t)) =ᶠ[𝓝 p] (fun t => P' t / P t) := by
    filter_upwards [lt_mem_nhds hp] with t ht
    exact ((dP t).log (P_pos ht).ne').deriv
  rw [deriv2_P,deriv_P,mul_comm (P p),sq (P' p)]
  exact ((ddP p).div (dP p) (P_pos hp).ne').congr_of_eventuallyEq he

theorem log_curvature (hp : -1 < p) (hu : p ≤ -19/20) :
    0 < deriv (deriv (fun t => Real.log (P t))) p := by
  rw [(log_jet hp).deriv]
  exact div_pos (det_pos hp hu) (pow_pos (P_pos hp) _)

/-! The prefactor and the affine reversal of the exponent. -/
def scaled (C Z s a : ℝ) : ℝ := C * Z^(a-1) * P ((1-a)/s)

variable {C Z s a : ℝ}

theorem exponent_lower (hs : 0 < s) (ha : a < 1+s) : -1 < (1-a)/s :=
  (lt_div_iff₀ hs).mpr (by linarith)

theorem exponent_upper (hs : 0 < s) (ha : 1+19*s/20 ≤ a) : (1-a)/s ≤ -19/20 :=
  (div_le_iff₀ hs).mpr (by linarith)

theorem scaled_pos (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s) (ha : a < 1+s) :
    0 < scaled C Z s a :=
  mul_pos (mul_pos hC (Real.rpow_pos_of_pos hZ _)) (P_pos (exponent_lower hs ha))

theorem scaled_log (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s) (ha : a < 1+s) :
    Real.log (scaled C Z s a) =
    Real.log C + (a-1)*Real.log Z + Real.log (P ((1-a)/s)) := by
  have hp := P_pos (exponent_lower hs ha)
  have hz := Real.rpow_pos_of_pos hZ (a-1)
  rw [scaled, Real.log_mul (mul_pos hC hz).ne' hp.ne',
    Real.log_mul hC.ne' hz.ne', Real.log_rpow hZ]

theorem scaled_slope (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s) (ha : a < 1+s) :
    deriv (fun t => Real.log (scaled C Z s t)) a =
    Real.log Z + deriv (fun v => Real.log (P v)) ((1-a)/s) * (-1/s) := by
  have hp := P_pos (exponent_lower hs ha)
  have he : (fun t => Real.log (scaled C Z s t)) =ᶠ[𝓝 a]
      fun t => Real.log C + (t-1)*Real.log Z + Real.log (P ((1-t)/s)) := by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact scaled_log hC hZ hs ht
  have h₀ := (((hasDerivAt_id' a).sub_const 1).mul_const (Real.log Z)).const_add (Real.log C)
  have h₁ := (dP ((1-a)/s)).log hp.ne'
  have h₂ := ((hasDerivAt_id' a).const_sub 1).div_const s
  rw [he.deriv_eq, h₁.deriv]
  simpa only [one_mul, Function.comp_def] using (h₀.add (h₁.comp a h₂)).deriv

theorem scaled_curvature (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s)
    (hl : 1+19*s/20 ≤ a) (hu : a < 1+s) :
    0 < deriv (deriv (fun t => Real.log (scaled C Z s t))) a := by
  have h₁ := exponent_lower hs hu
  have h₂ := exponent_upper hs hl
  have he : deriv (fun t => Real.log (scaled C Z s t)) =ᶠ[𝓝 a]
      fun t => Real.log Z + deriv (fun v => Real.log (P v)) ((1-t)/s) * (-1/s) := by
    filter_upwards [gt_mem_nhds hu] with t ht
    exact scaled_slope hC hZ hs ht
  have hd := ((hasDerivAt_id' a).const_sub 1).div_const s
  have hk := ((((log_jet h₁).comp a hd).mul_const (-1/s)).const_add (Real.log Z))
  rw [(hk.congr_of_eventuallyEq he).deriv, mul_assoc, ← sq]
  exact mul_pos (div_pos (det_pos h₁ h₂) (pow_pos (P_pos h₁) _))
    (sq_pos_of_ne_zero (div_ne_zero (by norm_num) hs.ne'))

theorem scaled_at (C Z : ℝ) (hs : 0 < s) (p : ℝ) :
    scaled C Z s (1-s*p) = C*Z^(-s*p)*P p := by
  rw [scaled, sub_sub_cancel, mul_div_cancel_left₀ _ hs.ne', show 1-s*p-1 = -s*p by ring]

theorem alpha_points (hs : 0 < s) :
    1 < 1-s*(-37/40) ∧ 1-s*(-37/40) < 1-s*(-38/40) ∧
    1-s*(-38/40) < 1-s*(-39/40) ∧ 1-s*(-39/40) < 1+s ∧
    1-s*(-38/40) = ((1-s*(-39/40))+(1-s*(-37/40)))/2 := by
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

theorem scaled_ratio (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s) :
    scaled C Z s (1-s*(-39/40)) * scaled C Z s (1-s*(-37/40)) /
    scaled C Z s (1-s*(-38/40))^2 = 1 + 109987/2351416^2 := by
  have h := scaled_pos hC hZ hs (by linarith : 1-s*(-38/40) < 1+s)
  apply (div_eq_iff (pow_pos h 2).ne').mpr
  have hr : Z^(-s*(-39/40)) * Z^(-s*(-37/40)) = (Z^(-s*(-38/40)))^2 := by
    rw [← Real.rpow_add hZ, sq, ← Real.rpow_add hZ]
    congr 1
    ring
  rw [scaled_at _ _ hs, scaled_at _ _ hs, scaled_at _ _ hs]
  calc
    _ = C^2 * (Z^(-s*(-39/40)) * Z^(-s*(-37/40))) * (P (-39/40)*P (-37/40)) := by ring
    _ = _ := by rw [hr]; unfold P; ring

theorem scaled_midpoint (hC : 0 < C) (hZ : 0 < Z) (hs : 0 < s) :
    scaled C Z s (1-s*(-38/40))^2 <
    scaled C Z s (1-s*(-39/40)) * scaled C Z s (1-s*(-37/40)) := by
  have h := scaled_pos hC hZ hs (by linarith : 1-s*(-38/40) < 1+s)
  apply (one_lt_div (pow_pos h 2)).mp
  rw [scaled_ratio hC hZ hs]
  norm_num

end Planar.Cubic
