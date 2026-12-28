import ONRoot

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B W : Set (Space n)}

open Polynomial
variable {P : ℕ → Polynomial ℝ} {Q : Polynomial ℝ} {S : Set ℝ}

variable {T : Polynomial ℝ} {δ : ℝ} {m : ℕ}

def rescale (δ : ℝ) (T : Polynomial ℝ) := C (δ^2)⁻¹ * (T-1)

theorem rescale_eval (δ : ℝ) (T : Polynomial ℝ) (t : ℝ) :
    (rescale δ T).eval t=(T.eval t-1)/δ^2 := by
  rw [rescale,eval_mul,eval_C,eval_sub,eval_one,inv_mul_eq_div]

theorem rescale_degree (hd : T.natDegree≤n) (δ : ℝ) : (rescale δ T).natDegree≤n :=
  (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le hd (by simp)))

theorem rescale_d (δ : ℝ) (T : Polynomial ℝ) :
    (rescale δ T).derivative=C (δ^2)⁻¹ * T.derivative ∧
    (rescale δ T).derivative.derivative=C (δ^2)⁻¹ * T.derivative.derivative := by
  simp only [rescale,derivative_mul,derivative_C,derivative_sub,derivative_one,
    zero_mul,zero_add,sub_zero,and_self]

theorem rescale_slope (m : ℕ) (δ : ℝ) (T : Polynomial ℝ) (t : ℝ) :
    logSlope m T t/δ^2 =
      (rescale δ T).derivative.eval t/(((m+2:ℕ):ℝ)*T.eval t) := by
  rw [logSlope,(rescale_d ..).1,eval_mul,eval_C,inv_mul_eq_div,div_right_comm]

theorem rescale_curvature (m : ℕ) (hδ : 0<δ) (T : Polynomial ℝ) (t : ℝ) :
    curvature m T t/δ^2 =
      δ^2*(logSlope m T t/δ^2)^2 -
      (rescale δ T).derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*T.eval t) := by
  rw [curvature,(rescale_d ..).2,eval_mul,eval_C,inv_mul_eq_div,sub_div,
    div_right_comm (T.derivative.derivative.eval t)]
  congr 1
  field_simp
  ring

end Planar.ON
