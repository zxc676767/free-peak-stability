import FGReference

noncomputable section
open Filter
open scoped Topology
namespace Planar.ZW

private theorem power_bound {n : ℕ} {l d p e C : ℝ}
    (hl : 0<l) (hd : 0<d) (hp : 0<p)
    (hb : (p*l^n)^(n+1) ≤ C*e^n) :
    (l^n/d)^(2*n) ≤ C*(e/(l*d)^2)^n*l^(n*(n+1))/p^(n+1) := by
  rw [le_div_iff₀ (pow_pos hp _),div_pow e,←pow_mul,←mul_div_assoc,
    div_mul_eq_mul_div,le_div_iff₀ (pow_pos (mul_pos hl hd) _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (pow_nonneg hl.le _))
  rw [mul_pow l,div_pow,div_mul_eq_mul_div,mul_comm (l^(2*n)),
    ←mul_assoc,div_mul_cancel₀ _ (pow_pos hd _).ne',mul_pow p,
    ←pow_mul,←pow_mul,mul_right_comm _ (p^(n+1)),←pow_add,
    mul_assoc (p^(n+1)),←pow_add]
  rw [show n*(2*n)+2*n=n*(n+1)+n*(n+1) by ring,mul_comm]

/-- A bound on the peak volume forces the small-height remainder to vanish
    on the scale of the first-order distance. -/
theorem vanish {n : ℕ} {l d p e : ℕ → ℝ} {P E C : ℝ}
    (hn : 2≤n) (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hd : ∀ j, 0<d j) (hp : 0<P) (hp' : Tendsto p atTop (𝓝 P))
    (he : Tendsto (fun j => e j/(l j*d j)^2) atTop (𝓝 E)) (_hc : 0<C)
    (hb : ∀ᶠ j in atTop, (p j*(l j)^n)^(n+1) ≤ C*(e j)^n) :
    Tendsto (fun j => (l j)^n/d j) atTop (𝓝 0) := by
  have ht := (((he.pow n).const_mul C).mul (hl'.pow (n*(n+1)))).div
    (hp'.pow (n+1)) (pow_pos hp _).ne'
  have hn' : 0<n := by omega
  rw [zero_pow (by positivity : n*(n+1)≠0),mul_zero,zero_div] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hb,hp'.eventually_const_lt hp,ht.eventually_lt_const (pow_pos hε (2*n))]
    with j hb' hp₀ hj
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (pow_pos (hl j) _) (hd j))]
  exact lt_of_pow_lt_pow_left₀ (2*n) hε.le
    ((power_bound (hl j) (hd j) hp₀ hb').trans_lt hj)

end Planar.ZW
