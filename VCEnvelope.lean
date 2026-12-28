import VCPowers

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def weight (n : ℕ) (s : ℝ) := (n:ℝ)*(2^n*(1+(normC n s)⁻¹)+1)

theorem weight_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < weight n s := by
  have hc := (tilted_exact hs).1
  unfold weight
  positivity

theorem lift_envelope (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K)
    (he : u-v ≤ K*(1+T s x)) (hp : Real.exp (-x)*u^n ≤ 1) :
    Real.exp (-x)*(u^n-v^n) ≤ weight n s * K := by
  have ht := T_pos s hx
  rcases le_total u v with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (pow_le_pow_left₀ hu h n))) (mul_nonneg (weight_pos hn hs).le hk)
  cases n with
  | zero => omega
  | succ n =>
    have hw : Real.exp (-x)*((1+T s x)*u^n) ≤ 2^(n+1)*(1+(normC (n+1) s)⁻¹)+1 := by
      apply le_trans (mul_le_mul_of_nonneg_left (power_young n (by positivity) hu)
        (Real.exp_pos _).le)
      rw [mul_add]
      exact add_le_add (exp_envelope _ hs hx) hp
    have he' := (pow_gap n hv h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1)) (pow_nonneg hu n))
    apply le_trans (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
    unfold weight
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) hk)]

end Planar.V.Cmp
