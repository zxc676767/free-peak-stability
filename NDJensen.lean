import LeastDimension

/-! Scalar step of the section induction. The weights in Jensen's inequality
incorporate the heights of the two maximal sections. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

variable {u v x y a b z : ℝ}

theorem weight_pos (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) : 0 < a*u+b*v := by
  rcases ha.eq_or_lt with h|h
  · have e : b = 1 := by linarith
    simpa only [← h,e,zero_mul,one_mul,zero_add] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)

theorem jensen (n : ℕ) (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a*x+b*y)^(n+1) ≤
      (a*u+b*v)^n * (a*(x^(n+1)/u^n)+b*(y^(n+1)/v^n)) := by
  let w := a*u+b*v
  have hw : 0 < w := weight_pos hu hv ha hb he
  have hs : a*u/w + b*v/w = 1 := by rw [← add_div]; exact div_self hw.ne'
  have h := (convexOn_pow (𝕜:=ℝ) (n+1)).2
    (show x/u ∈ Ici 0 from div_nonneg hx hu.le)
    (show y/v ∈ Ici 0 from div_nonneg hy hv.le)
    (div_nonneg (mul_nonneg ha hu.le) hw.le)
    (div_nonneg (mul_nonneg hb hv.le) hw.le) hs
  simp only [smul_eq_mul] at h
  have e : a*u/w*(x/u) + b*v/w*(y/v) = (a*x+b*y)/w := by
    field_simp
    ring
  have r (d z k : ℝ) (hk : 0 < k) :
      d*k/w*(z/k)^(n+1) = d*(z^(n+1)/k^n)/w := by
    rw [div_pow,pow_succ k]
    field_simp
    ring
  rw [e,r a x u hu,r b y v hv,← add_div,div_pow,pow_succ w,div_mul_eq_div_div] at h
  exact (div_le_iff₀ (pow_pos hw n)).mp ((div_le_div_iff_of_pos_right hw).mp h) |>.trans_eq
    (mul_comm _ _)

theorem final_root (n : ℕ) (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : a*(x/u^n)+b*(y/v^n) ≤ z/(a*u+b*v)^n) :
    a*x^(1/((n+1:ℕ):ℝ)) + b*y^(1/((n+1:ℕ):ℝ)) ≤ z^(1/((n+1:ℕ):ℝ)) := by
  simp only [one_div]
  have hX := Real.rpow_nonneg hx (((n+1:ℕ):ℝ)⁻¹)
  have hY := Real.rpow_nonneg hy (((n+1:ℕ):ℝ)⁻¹)
  have hj := jensen n hu hv ha hb he hX hY
  rw [Real.rpow_inv_natCast_pow hx (Nat.succ_ne_zero _),
    Real.rpow_inv_natCast_pow hy (Nat.succ_ne_zero _)] at hj
  apply (pow_le_pow_iff_left₀ (add_nonneg (mul_nonneg ha hX) (mul_nonneg hb hY))
    (Real.rpow_nonneg hz _) (Nat.succ_ne_zero n)).mp
  rw [Real.rpow_inv_natCast_pow hz (Nat.succ_ne_zero _)]
  exact hj.trans ((le_div_iff₀' (pow_pos (weight_pos hu hv ha hb he) n)).mp h)

end Planar.ND