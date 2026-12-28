import QBAsymptotic
import QBThirdBound

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


theorem Rate.thirdSum_abs (h : Rate r β) (j : ℕ) :
    |thirdSum r β j| ≤ 4 * B r j * L r β j := by
  unfold thirdSum
  calc
    _ ≤ ∑ i ∈ Finset.range j, |QL.third (c r β i) + 2*e r β i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range j, 4*(r*(N i:ℝ))*L r β j :=
      Finset.sum_le_sum (fun _ hi => h.third_abs (Finset.mem_range.mp hi).le)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum, B,Nat.cast_mul,Nat.cast_sum]

theorem Rate.third_prev (h : Rate r β) :
    Tendsto (fun j => thirdSum r β j / (L r β j)^3) atTop (𝓝 0) := by
  have ht := h.B_limit.const_mul (4/β)
  rw [mul_zero] at ht
  have hn := ht.neg
  rw [neg_zero] at hn
  have he (j : ℕ) : |thirdSum r β j / (L r β j)^3| ≤
      4/β * (β*B r j / (L r β j)^2) := by
    have hp := h.pos
    have hl := h.L_pos j
    rw [abs_div,abs_of_pos (show 0 < L r β j ^ 3 by positivity)]
    apply (div_le_div_of_nonneg_right (h.thirdSum_abs j) (by positivity : 0 ≤ L r β j ^ 3)).trans_eq
    field_simp
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht
    (fun j => (abs_le.mp (he j)).1) (fun j => (abs_le.mp (he j)).2)

theorem Rate.third_final (h : Rate r β) :
    Tendsto (fun j => (QL.third (c r β j) + 2*e r β j)/(L r β j)^3)
      atTop (𝓝 (-(v r β)^3/135)) := by
  have ht := h.L_top.const_div_atTop 1
  have hx := h.v_limit
  have ha := ((ht.pow 3).div_const 4).sub ((hx.const_mul (2/9)).mul (ht.pow 2))
  have hb := (ha.add (((hx.pow 2).const_mul (5/72)).mul ht)).sub ((hx.pow 3).div_const 135)
  have hc := hb.add ((h.e_scaled.const_mul 2).mul ht)
  simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),
    zero_div, mul_zero, sub_zero, add_zero,zero_sub, neg_div] at hc ⊢
  apply hc.congr'
  filter_upwards with j
  rw [QL.third]
  ring

theorem Rate.third_limit (h : Rate r β) :
    Tendsto (fun j => thirdSum r β (j+1)/(L r β j)^3)
      atTop (𝓝 (-(v r β)^3/135)) := by
  have ht := h.third_prev.add h.third_final
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with j
  rw [thirdSum,thirdSum,Finset.sum_range_succ,← add_div]

end Planar.QB
