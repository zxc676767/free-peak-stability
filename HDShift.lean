import HDStirling
import HDScale

/-! Shift from the nominal cutoff to the matched one. The power
correction is bounded before the displacement is known to vanish. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.HD
open BP

def powerShift (x : ℝ) (n : ℕ) (c : ℝ) := (c/(x*(n:ℝ)))^(n+1)

variable {x θ c u : ℝ} {n : ℕ}

theorem powerShift_bounds (hx : 0 < x) (hn : 0 < n) (hu : 0 ≤ u)
    (he : c - x*n = u) :
    1 ≤ powerShift x n c ∧ powerShift x n c ≤ Real.exp (2*u/x) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < x*(n:ℝ) := by positivity
  have hi : 1 ≤ c/(x*(n:ℝ)) := (one_le_div ht).mpr (by linarith only [hu,he])
  refine ⟨one_le_pow₀ hi,?_⟩
  have hl : c/(x*(n:ℝ)) ≤ Real.exp (u/(x*(n:ℝ))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [he]
  apply (pow_le_pow_left₀ (zero_le_one.trans hi) hl (n+1)).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_succ]
  rw [← mul_div_assoc,div_le_div_iff₀ ht hx]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hu hx.le)]

theorem shift_identity (hx : 0 < x) (hn : 0 < n) (he : c - x*n = u) :
    w (n+1) c = scale x n * stir n * Real.exp (-u) * powerShift x n c := by
  have he' : Real.exp (-c) = Real.exp (-(x*n)) * Real.exp (-u) := by
    rw [← Real.exp_add, show -(x*n)+ -u = -c by linarith]
  rw [scale_identity hx,w,w,he',powerShift,div_pow]
  have ht : 0 < (x*(n:ℝ))^(n+1) := by positivity
  field_simp
  ring

theorem r_factor (hx : 0 < x) (hn : 0 < n) (hc : 0 < c)
    (he : c - x*n = r n c) :
    r n c = scale x n * (stir n/H n c) * (Real.exp (-r n c) * powerShift x n c) := by
  conv_lhs => rw [r_eq n hc,shift_identity hx hn he]
  ring

variable {b : ℕ → ℝ}

theorem stir_tail (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.high 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => stir n/H n (b n)) atTop (𝓝 1) := by
  have hv := tail_limit (sub_lt_self _ ht.1) hp (high_scale ht hp he)
  have h := stir_limit.div hv one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun n => div_div_div_cancel_right₀
    (by positivity : (n.factorial:ℝ) ≠ 0) _ _)

end Planar.HD
