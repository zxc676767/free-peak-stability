import JNCrit

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

theorem low_left (hn : 0 < n) (hx : x ≤ 32*D)
    (hl : z*den (n-1)*(poly x 64 + x^64) ≤ x^n*den 64 + z*poly x (n-1)*den 64) :
    lowTest n (point z) (point x) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (pow_pos posD n)
  rw [scaled_low hn]
  apply nonpos_of_mul_nonpos_right _ (pos_den 64)
  have ht : (z:ℝ)*den (n-1)*((poly x 64:ℝ) + (x:ℝ)^64) ≤
      (x:ℝ)^n*den 64 + z*(poly x (n-1):ℝ)*den 64 := by exact_mod_cast hl
  linarith only [ht,mul_le_mul_of_nonneg_left (exp_interval x hx).2
    (by positivity : 0 ≤ (z:ℝ)*den (n-1))]

theorem low_right (hn : 0 < n) (hx : x ≤ 32*D)
    (hl : x^n*den 64 + z*poly x (n-1)*den 64 ≤ z*den (n-1)*poly x 64) :
    0 ≤ lowTest n (point z) (point x) := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos posD n)
  rw [scaled_low hn]
  apply nonneg_of_mul_nonneg_right _ (pos_den 64)
  have ht : (x:ℝ)^n*den 64 + z*(poly x (n-1):ℝ)*den 64 ≤
      (z:ℝ)*den (n-1)*(poly x 64:ℝ) := by exact_mod_cast hl
  linarith only [ht,mul_le_mul_of_nonneg_left (exp_interval x hx).1
    (by positivity : 0 ≤ (z:ℝ)*den (n-1))]

theorem high_left (hl : x*poly x n ≤ z*poly x n + x^(n+1)) :
    highTest n (point z) (point x) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (pow_pos posD (n+1))
  rw [scaled_high]
  have ht : (x:ℝ)*poly x n ≤ z*(poly x n:ℝ) + (x:ℝ)^(n+1) := by exact_mod_cast hl
  linarith only [ht]

theorem high_right (hl : z*poly x n + x^(n+1) ≤ x*poly x n) :
    0 ≤ highTest n (point z) (point x) := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos posD (n+1))
  rw [scaled_high]
  have ht : z*(poly x n:ℝ) + (x:ℝ)^(n+1) ≤ (x:ℝ)*poly x n := by exact_mod_cast hl
  linarith only [ht]

end Planar.JN
