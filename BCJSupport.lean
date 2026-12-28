import BCJBase

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCJ
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

theorem pos_support (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) :
    price n s (-d) ≤ price n s (-c)+(d-c)*(q n s-a n s (-c)) :=
  (price_support (by omega) hs (YJ.flip hc) (YJ.flip hd)).trans_eq (by ring)

theorem neg_support (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (u : ℝ) :
    negPrice n s d u ≤ negPrice n s c u+(d-c)*negSlope n s c u := by
  by_cases hu : u=0
  · simpa only [negPrice,negSlope,if_pos hu] using IDE.star_support hn hs hc hd
  simpa only [negPrice,negSlope,if_neg hu] using price_support (by omega) hs hc hd

theorem support (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (k y : ι → ℝ) :
    game n s k m d y ≤ game n s k m c y + (d-c)*slope n s k m c y := by
  unfold game slope cost
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold charge
  have h₁ := mul_le_mul_of_nonneg_left (pos_support hn hs hc hd) (le_max_right (y i) 0)
  have h₂ := mul_le_mul_of_nonneg_left (neg_support hn hs hc hd (k i)) (le_max_right (-(y i)) 0)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (hm i)).trans_eq (by ring)

end Planar.BCJ
