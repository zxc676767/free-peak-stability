import QBNormal
import QLMixed

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


def thirdSum (r : ℕ) (β : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (QL.third (c r β i) + 2*e r β i)

theorem Rate.sqrt_le_L (h : Rate r β) {i : ℕ} (hij : i ≤ j) :
    Real.sqrt (N i) ≤ L r β j := by
  apply Real.sqrt_le_sqrt
  have h1 : (N i:ℝ) ≤ N j := by exact_mod_cast N_strict.monotone hij
  have h3 : (r:ℝ)*N j ≤ B r (j+1) := by
    rw [B_succ,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  linarith only [h1,mul_le_mul_of_nonneg_left h3 h.pos.le,
    mul_le_mul_of_nonneg_right h.lower.le (Nat.cast_nonneg (α:=ℝ) (N j))]

theorem c_pos (r : ℕ) (β : ℝ) (i : ℕ) : 0 < c r β i :=
  div_pos (by exact_mod_cast N_pos i) (D_pos _ _ (N_pos i))

theorem Rate.c_sqrt (h : Rate r β) (i : ℕ) :
    c r β i ≤ Real.sqrt (N i) := by
  rw [c,end_ratio _ _ (N_pos i)]
  exact h.x_le (N_ge i)

theorem Rate.e_le (h : Rate r β) (i : ℕ) : (e r β i:ℝ) ≤ r*N i := by
  have he := h.floor_le (le_refl (N i))
  rw [at_end] at he
  change (E r β (N i) (N i):ℝ) ≤ _
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (N i),
    mul_le_mul_of_nonneg_right h.lt.le (show (0:ℝ) ≤ r*N i by positivity)]

private theorem third_abs {x y a b z : ℝ}
    (hx : 0 < x) (hx' : x^2 ≤ a) (hxz : x ≤ z) (hy : 0 ≤ y) (hy' : y ≤ b)
    (ha : 1 ≤ a) (hab : a ≤ b) (hz : 1 ≤ z) :
    |QL.third x + 2*y| ≤ 4 * b * z := by
  have hb : 0 ≤ b := by linarith
  have hb' : b ≤ b*z := le_mul_of_one_le_right hb hz
  have hc : x ≤ a := by nlinarith [sq_nonneg (x-1)]
  have hd : x^3 ≤ b*z := by
    rw [pow_succ]
    exact mul_le_mul (hx'.trans hab) hxz hx.le hb
  rw [QL.third,abs_le]
  constructor <;> linarith only [hx,hx',hy,hy',ha,hab,hb',hc,hd,sq_nonneg x,
    show 0 < x^3 by positivity]

theorem Rate.third_abs (h : Rate r β) {i : ℕ} (hij : i ≤ j) :
    |QL.third (c r β i) + 2*e r β i| ≤ 4 * (r * (N i:ℝ)) * L r β j := by
  have hu := h.c_sqrt i
  have hv := h.sqrt_le_L hij
  have hn : (1:ℝ) ≤ N i := by exact_mod_cast N_pos i
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.r_pos
  have hc := c_pos r β i
  apply Planar.QB.third_abs hc _ (hu.trans hv) (Nat.cast_nonneg _) (h.e_le i) hn
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hr)
  · rw [← Real.sqrt_one];exact (Real.sqrt_le_sqrt hn).trans hv
  exact (pow_le_pow_left₀ hc.le hu 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))

end Planar.QB
