import JIRegion

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

def D : ℕ := 10^14
def point (x : ℕ) : ℝ := x / (D:ℝ)
def den (n : ℕ) := n.factorial * D^n
def poly (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*D*poly x n + x^(n+1)

theorem posD : 0 < (D:ℝ) := by unfold D;positivity
theorem pos_den (n : ℕ) : 0 < (den n:ℝ) := by unfold den D;positivity
theorem pt_pos (hx : 0 < x) : 0 < point x := div_pos (by positivity) posD
theorem pt_nn (x : ℕ) : 0 ≤ point x := div_nonneg (by positivity) posD.le

theorem poly_cast (x n : ℕ) :
    (poly x n : ℝ) = den n * S n (point x) := by
  have hd := posD
  induction n with
  | zero => simp [poly,den,S]
  | succ n ih =>
    rw [poly,Nat.cast_add,Nat.cast_mul,ih,S,S,Finset.sum_range_succ (n:=n+1),den,den,
      Nat.factorial_succ,pow_succ D]
    push_cast
    have he : point x ^ (n+1) = (x:ℝ)^(n+1)/(D:ℝ)^(n+1) := div_pow _ _ _
    rw [he]
    field_simp
    ring

theorem exp_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 32) :
    Real.exp x ≤ S 64 x + x^64 / (64:ℕ).factorial := by
  have hh : ‖(x:ℂ)‖ / ((64:ℕ).succ:ℂ).re ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,Complex.natCast_re]
    norm_num
    linarith
  rw [Complex.natCast_re] at hh
  have he := Complex.exp_bound' (n:=64) hh
  have hr : |Real.exp x - ∑ i ∈ Finset.range 64, x^i / (i.factorial:ℝ)| ≤
      |x| ^ 64 / (64:ℕ).factorial * 2 := by
    exact_mod_cast he
  rw [abs_of_nonneg hx] at hr
  rw [S,Finset.sum_range_succ]
  linarith only [(le_abs_self _).trans hr]

theorem exp_interval (x : ℕ) (hx : x ≤ 32*D) :
    (poly x 64:ℝ) ≤ den 64 * Real.exp (point x) ∧
    den 64 * Real.exp (point x) ≤ (poly x 64:ℝ) + (x:ℝ)^64 := by
  have hd := posD
  have hu : point x ≤ 32 := (div_le_iff₀ hd).mpr (by exact_mod_cast hx)
  rw [poly_cast]
  refine ⟨mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (pt_nn x) 65)
    (pos_den _).le,(mul_le_mul_of_nonneg_left (exp_upper (pt_nn x) hu) (pos_den _).le).trans_eq ?_⟩
  rw [mul_add]
  congr 1
  rw [den,point,Nat.cast_mul,Nat.cast_pow,div_pow]
  field_simp
  ring

end Planar.JN
