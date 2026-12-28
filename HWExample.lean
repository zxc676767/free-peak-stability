import HWResult

noncomputable section
open Set Real
namespace Planar.Warp
variable {x y z c t : ℝ}
theorem tails_small : tail3 10 < 1 ∧ tail2 10 < 1 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828) exp_one.le 10
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  unfold tail3 tail2
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _), div_lt_iff₀ (exp_pos _)]
  constructor <;> linarith only [h]

theorem root3 (h : 1 ≤ t) (ht : t < 6) : ∃ x, 0 < x ∧ tail3 x = t := by
  have h0 : tail3 0 = 6 := by norm_num [tail3]
  have hc : Continuous tail3 := continuous_iff_continuousAt.mpr fun x => (dtail3 x).continuousAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (a:=(0:ℝ)) (b:=10)
    (by norm_num) hc.continuousOn (show t ∈ Icc (tail3 10) (tail3 0) from
      ⟨tails_small.1.le.trans h, ht.le.trans h0.ge⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,he⟩
  rintro rfl
  linarith

theorem root2 (h : 1 ≤ t) (ht : t < 2) : ∃ x, 0 < x ∧ tail2 x = t := by
  have h0 : tail2 0 = 2 := by norm_num [tail2]
  have hc : Continuous tail2 := continuous_iff_continuousAt.mpr fun x => (dtail2 x).continuousAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (a:=(0:ℝ)) (b:=10)
    (by norm_num) hc.continuousOn (show t ∈ Icc (tail2 10) (tail2 0) from
      ⟨tails_small.2.le.trans h, ht.le.trans h0.ge⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,he⟩
  rintro rfl
  linarith

theorem example_three :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    tail3 x = 3*(1-61/1000) ∧ tail3 y = 3*(1-(-61/1000)) ∧
    tail2 z = 1-(-61/1000) ∧ BoxBounds (mass3 x) (mass3 y) (mass2 z) ∧
    0 < energy ∧ 261356/1000000 < numerator / Real.sqrt energy := by
  obtain ⟨x,hx,tx⟩ := root3 (t:=3*(1-61/1000)) (by norm_num) (by norm_num)
  obtain ⟨y,hy,ty⟩ := root3 (t:=3*(1-(-61/1000))) (by norm_num) (by norm_num)
  obtain ⟨z,hz,tz⟩ := root2 (t:=1-(-61/1000)) (by norm_num) (by norm_num)
  exact ⟨x,y,z,hx,hy,hz,tx,ty,tz,certificate hx hy hz tx ty tz⟩
end Planar.Warp
