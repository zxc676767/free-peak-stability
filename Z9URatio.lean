import Z9UGamma
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z9U
open ND Dimension Z9R ProbabilityTheory
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c d t u v z : ℝ} {R : ℝ → ℝ}

def coeff (n : ℕ) (d : ℝ) := Real.exp (-d)/(n.factorial:ℝ)

def ratio (R : ℝ → ℝ) (d x : ℝ) := R x/(x+d)

theorem g_eq (hn : 0 < n) (x d : ℝ) :
    g n (x+d) = Real.exp (-x)*(n:ℝ)*(x+d)^(n-1)*coeff n d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold g coeff HD.w
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,neg_add,Real.exp_add]
  field_simp
  ring

theorem r_eq (n : ℕ) (x d : ℝ) :
    r n (x+d) = Real.exp (-x)*(x+d)^n*coeff n d := by
  unfold r coeff HD.w
  rw [neg_add,Real.exp_add]
  ring

theorem weight_eq (f : Space n → ℝ) (R : ℝ → ℝ) (hx : 0 < x) (hd : 0 < x+d) :
    weight f R x = Real.exp (-x)*(n:ℝ)*(x+d)^(n-1)*
      ((ratio R d x)^(n-1)*D R x) := by
  rw [weight,if_pos hx,shape,ratio,div_pow]
  field_simp
  ring

theorem weight_lt (hn : 0 < n) (hx : 0 < x) (hd : 0 < x+d) :
    weight f R x < g n (x+d) ↔ ratio R d x^(n-1)*D R x < coeff n d := by
  rw [weight_eq f R hx hd,g_eq hn]
  constructor
  · exact fun h => lt_of_mul_lt_mul_left h (by positivity)
  exact fun h => mul_lt_mul_of_pos_left h (by positivity)

theorem ratio_cmp (h : Z9R.Profile f R) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x+d) (hy' : 0 < y+d)
    (hs : (x-y)*D R y ≤ (x-y)*ratio R d y) :
    ratio R d x ≤ ratio R d y := by
  have he : ratio R d y*(y+d) = R y := div_mul_cancel₀ _ hy'.ne'
  apply (div_le_iff₀ hx').mpr
  linarith only [h.tangent hy hx,he,hs]

theorem increasing (h : Z9R.Profile f R) (hn : 0 < n)
    (hy : 0 < y) (hy' : 0 < y+d) (he : weight f R y < g n (y+d))
    (hs : ratio R d y < D R y) :
    0 < d ∧ ∀ x : ℝ, 0 < x → x ≤ y → Z8F.rho f x ≤ r n (x+d) := by
  have hd : 0 < d := by
    by_contra! hd
    have hm := mul_le_mul_of_nonneg_right (add_le_of_nonpos_right hd : y+d ≤ y) (h.D_nn hy)
    linarith only [hm,h.origin hy,(div_lt_iff₀ hy').mp hs]
  refine ⟨hd,?_⟩
  intro x hx hxy
  have hx' := add_pos hx hd
  have h₁ := ratio_cmp h hx hy hx' hy'
    (mul_le_mul_of_nonpos_left hs.le (sub_nonpos.mpr hxy))
  have h₂ : 0 ≤ ratio R d x := div_nonneg (h.positive x hx).le hx'.le
  have h₃ : (ratio R d x)^n ≤ coeff n d := by
    apply (pow_le_pow_left₀ h₂ h₁ n).trans
    apply le_trans _ ((weight_lt hn hy hy').mp he).le
    rw [show (ratio R d y)^n = (ratio R d y)^(n-1)*ratio R d y by
      rw [←pow_succ,Nat.sub_add_cancel hn]]
    exact mul_le_mul_of_nonneg_left hs.le (pow_nonneg (h₂.trans h₁) _)
  rw [h.identity x hx,r_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_comm]
  rw [ratio,div_pow,div_le_iff₀ (by positivity : 0 < (x+d)^n)] at h₃
  exact h₃

theorem decreasing (h : Z9R.Profile f R) (hn : 0 < n)
    (hy : 0 < y) (hy' : 0 < y+d) (he : weight f R y < g n (y+d))
    (hs : D R y ≤ ratio R d y) (hyz : y ≤ z) :
    weight f R z < g n (z+d) := by
  have hz := hy.trans_le hyz
  have hz' : 0 < z+d := by linarith
  have h₁ := ratio_cmp h hz hy hz' hy'
    (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hyz))
  have h₂ : 0 ≤ ratio R d z := div_nonneg (h.positive z hz).le hz'.le
  apply (weight_lt hn hz hz').mpr
  apply lt_of_le_of_lt _ ((weight_lt hn hy hy').mp he)
  exact mul_le_mul (pow_le_pow_left₀ h₂ h₁ _) (h.D_mono hy hz hyz)
    (h.D_nn hz) (pow_nonneg (h₂.trans h₁) _)

end Planar.Z9U
