import QLNoiseBase
import QBBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

def A (x e : ℝ) := (e-1)/2 + x*(latent e+1/3)
def third (x : ℝ) := 1/4 - (2/9)*x + (5/72)*x^2 - x^3/135
def term (m p : ℕ) (e : ℝ) := e^m * Real.exp (-e/2)^p

theorem term_val (m p : ℕ) : (∫ e, term m p e ∂CX.noise) =
    (1/(1+(p:ℝ)/2))^(m+1)*(Nat.factorial m:ℝ) := by
  have he (e : ℝ) : Real.exp (-e)*term m p e =
      e^m * Real.exp (-((1+(p:ℝ)/2)*e)) := by
    rw [term,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add]
    ring_nf
  rw [CX.noise_int,integral_Ici_eq_integral_Ioi]
  simp only [he]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=(m:ℝ)+1) (r:=1+(p:ℝ)/2) (by positivity) (by positivity)
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial,← Nat.cast_succ] at h
  simp only [Real.rpow_natCast] at h
  exact h

theorem term_int (m p : ℕ) : Integrable (term m p) CX.noise := by
  by_contra h
  have he := term_val m p
  rw [integral_undef h] at he
  have hp : 0 < (Nat.factorial m:ℝ) := by exact_mod_cast Nat.factorial_pos m
  exact (by positivity : 0 < (1/(1+(p:ℝ)/2))^(m+1)*(Nat.factorial m:ℝ)).ne he

end Planar.QL
