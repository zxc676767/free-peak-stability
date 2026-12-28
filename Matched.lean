import Gap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Matching two moments

This module gives the gap and equality test of Proposition 8.7 when
the two moments match a specified scaled hinge. The derivative calculation
for Corollary 8.8 is conditional on the indicated moment derivatives.
-/

noncomputable section
open MeasureTheory Set
namespace Planar
variable {q x c : ℝ} {z : ℝ → ℝ}

/-- The auxiliary functional in distribution-function coordinates. -/
def auxW (q : ℝ) (z : ℝ → ℝ) := piM q (fun t => z t ^ 2) - rho q z ^ 2

theorem matched_gap (hq : 0 < q) (hx : 0 ≤ x) (hz : Nice z)
    (hr : rho q z = c * rho q (hinge x)) (he : piM q z = c * piM q (hinge x)) :
    auxW q z - auxW q (fun t => c * hinge x t) =
      piM q (fun t => (z t - c * hinge x t)^2) + 2*c*contact q x z := by
  have hs : (fun t => (c * hinge x t)^2) = (fun t => c^2 * (hinge x t)^2) :=
    funext fun _ => mul_pow _ _ _
  unfold auxW
  rw [hs, pi_mul, rho_mul, pi_sq_sub hq hz (nice_hinge hx), hsq hq hx,
    (contact_eval hq hx hz).2, hr, he]
  ring

theorem matched_bound (hq : 0 < q) (hx : 0 ≤ x) (hc : 0 ≤ c) (hz : Nice z)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ z t)
    (hr : rho q z = c * rho q (hinge x)) (he : piM q z = c * piM q (hinge x)) :
    auxW q (fun t => c * hinge x t) ≤ auxW q z ∧
    (auxW q z = auxW q (fun t => c * hinge x t) ↔
      ∀ᵐ t ∂unitM, z t = c * hinge x t) := by
  have hi := pi_zero_iff hq (hz.sub ((nice_const c).mul (nice_hinge hx))).sq
    (fun _ _ => sq_nonneg _)
  have ht := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)
    (contact_nonneg hq hx hz hn).1
  have hid := matched_gap hq hx hz hr he
  refine ⟨sub_nonneg.mp (hid.symm ▸ add_nonneg hi.1 ht), ?_⟩
  constructor
  · intro e
    have hp : piM q (fun t => (z t - c * hinge x t)^2) = 0 := by linarith [hi.1]
    filter_upwards [hi.2.mp hp] with t h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · intro e
    unfold auxW
    rw [rho_mul, hr]
    congr 1
    unfold piM
    apply integral_congr_ae
    filter_upwards [e] with t ht
    simp only [ht]

/-- Differentiation of the ratio in Corollary 8.8. The parameter k at
the evaluation point is x/α. This polynomial form requires no division
by d x and keeps both derivatives of the moving moments. -/
theorem matched_ratio_derivative {d e N : ℝ → ℝ} {d' e' k : ℝ}
    (hd : HasDerivAt d d' x) (he : HasDerivAt e e' x)
    (hn : HasDerivAt N (2 * (e' - k*d')) x)
    (hval : N x = e x - k * d x) (hne : e x ≠ d x) :
    HasDerivAt (fun t => (N t - d t ^ 2) / (e t - d t)^2)
      (2 * (d x + k - 1) * (e' * d x - e x * d') / (e x - d x)^3) x := by
  have hs := sub_ne_zero.mpr hne
  have hv := (hn.sub (hd.pow 2)).div ((he.sub hd).pow 2) (pow_ne_zero 2 hs)
  convert hv using 1
  norm_num
  rw [hval]
  field_simp
  ring

end Planar
