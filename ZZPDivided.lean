import OPAsymptote
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.ZZ
open OP
variable {n : ℕ} {a b c D r X Y : ℕ → ℝ} {C u v K Q : ℝ}

private theorem divided_limit (n : ℕ) (hx : Tendsto X atTop (𝓝 K))
    (hy : Tendsto Y atTop (𝓝 K)) :
    Tendsto (fun j => divided n (X j) (Y j)) atTop (𝓝 ((n:ℝ)*K^(n-1))) := by
  rw [← divided_diag]
  exact ((divided_cont n).tendsto (K,K)).comp (hx.prodMk_nhds hy)

/-- Recover the signed linear variation from the truncated power variation.
Positivity at the limiting height removes the truncation eventually. -/
theorem recover (hn : 0<n) (hK : 0<K) (hx : Tendsto X atTop (𝓝 K))
    (hD : ∀ j, 0<D j) (hD' : Tendsto D atTop (𝓝 0))
    (h : Tendsto (fun j => (X j^n-(max (Y j) 0)^n)/D j) atTop (𝓝 Q)) :
    Tendsto (fun j => (X j-Y j)/D j) atTop (𝓝 (Q/((n:ℝ)*K^(n-1)))) := by
  have hp : Tendsto (fun j => (max (Y j) 0)^n) atTop (𝓝 (K^n)) := by
    have ht := (hx.pow n).sub (h.mul hD')
    rw [mul_zero,sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    rw [div_mul_cancel₀ _ (hD j).ne',sub_sub_cancel]
  have hy : Tendsto (fun j => max (Y j) 0) atTop (𝓝 K) := by
    have ht := hp.rpow_const (p:=(n:ℝ)⁻¹) (Or.inr (by positivity))
    rw [Real.pow_rpow_inv_natCast hK.le hn.ne'] at ht
    exact ht.congr' (Eventually.of_forall fun j =>
      Real.pow_rpow_inv_natCast (le_max_right _ _) hn.ne')
  have hd := divided_limit n hx hy
  have hd₀ : 0<(n:ℝ)*K^(n-1) := by positivity
  refine (h.div hd hd₀.ne').congr' ?_
  filter_upwards [hy.eventually_const_lt hK,hd.eventually_const_lt hd₀] with j hj hj'
  have he : max (Y j) 0=Y j := max_eq_left (((lt_max_iff.mp hj).resolve_right (lt_irrefl _)).le)
  simp only [Pi.div_apply]
  rw [divided_eq,div_right_comm,mul_div_cancel_right₀ _ hj'.ne',he]

/-- Reconstruct the signed power variation at any positive height. -/
theorem repower (n : ℕ) (hK : 0<K) (hx : Tendsto X atTop (𝓝 K))
    (hD : ∀ j, 0<D j) (hD' : Tendsto D atTop (𝓝 0))
    (h : Tendsto (fun j => (X j-Y j)/D j) atTop (𝓝 Q)) :
    Tendsto (fun j => (X j^n-(max (Y j) 0)^n)/D j) atTop (𝓝 (Q*((n:ℝ)*K^(n-1)))) := by
  have hy : Tendsto Y atTop (𝓝 K) := by
    have ht := hx.sub (h.mul hD')
    rw [mul_zero,sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    rw [div_mul_cancel₀ _ (hD j).ne',sub_sub_cancel]
  refine (h.mul (divided_limit n hx hy)).congr' ?_
  filter_upwards [hy.eventually_const_lt hK] with j hj
  rw [max_eq_left hj.le,divided_eq,div_mul_eq_mul_div]

end Planar.ZZ
