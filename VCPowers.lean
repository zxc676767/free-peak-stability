import VCRoot

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


theorem pow_gap (n : ℕ) (hv : 0 ≤ v) (hu : v ≤ u) :
    u^(n+1)-v^(n+1) ≤ (n+1:ℝ)*(u-v)*u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ u (n+1),pow_succ v (n+1),Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (hv.trans hu)
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hu (n+1)) (sub_nonneg.mpr hu)
    rw [pow_succ u n,pow_succ v n] at h e ⊢
    linarith only [h,e]

theorem power_young (n : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v^n ≤ u^(n+1)+v^(n+1) := by
  rw [pow_succ',pow_succ']
  rcases le_total u v with he|he
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right he (by positivity))
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv he n) hu) (by positivity)

theorem exp_envelope (n : ℕ) (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) :
    Real.exp (-x)*(1+T s x)^n ≤ 2^n*(1+(normC n s)⁻¹) := by
  have hc := (tilted_exact hs).1
  have hp : Real.exp (-x)*(T s x)^n ≤ (normC n s)⁻¹ := by
    have hq := p_bound (μ:=Center.cube n) (Center.W_measurable n s) x
    rw [ND.reference_density hs hx] at hq
    rw [← one_div,le_div_iff₀ hc]
    linarith only [hq]
  have h0 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases le_total 1 (T s x) with he|he
  · have ha : 1+T s x ≤ 2*T s x := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) ha n) (Real.exp_pos _).le)
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
  have ht := T_pos s hx
  have ha : 1+T s x ≤ 2 := by linarith
  exact (mul_le_mul h0 (pow_le_pow_left₀ (by positivity) ha n) (by positivity) zero_le_one).trans
    (by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end Planar.V.Cmp
