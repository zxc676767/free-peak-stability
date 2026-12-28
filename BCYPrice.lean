import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCY
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}

theorem mid_mem (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) :
    (c+d)/2∈Ioo (-1:ℝ) 1 :=
  ⟨by linarith only [hc.1,hd.1],by linarith only [hc.2,hd.2]⟩

theorem price_mid (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hne : c≠d) :
    price n s c+price n s d < 2*price n s ((c+d)/2) := by
  have hu := mid_mem hc hd
  have hx : (c+d)/2≠c := fun h => hne (by linarith only [h])
  linarith only [price_support_lt hn hs hu hc hx,price_support hn hs hu hd]

theorem negative_mid (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hne : c≠d) (k : ℝ) :
    negPrice n s c k+negPrice n s d k < 2*negPrice n s ((c+d)/2) k := by
  by_cases hk : k=0
  · simp only [negPrice,if_pos hk,priceStar,←mul_add]
    rw [mul_left_comm 2]
    exact mul_lt_mul_of_pos_left (price_mid (by omega) (reduced_pos hn hs) hc hd hne)
      (factor_pos hn hs)
  simp only [negPrice,if_neg hk]
  exact price_mid (by omega) hs hc hd hne

theorem charge_mid (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hne : c≠d) (k : ℝ) {u : ℝ}
    (hu : u≠0) :
    charge (price n s (-c)) (negPrice n s c k) u+
    charge (price n s (-d)) (negPrice n s d k) u <
    2*charge (price n s (-((c+d)/2))) (negPrice n s ((c+d)/2) k) u := by
  rcases lt_or_gt_of_ne hu with hu|hu
  · simp only [charge,max_eq_right hu.le,max_eq_left (neg_nonneg.mpr hu.le),
      zero_mul,zero_add,←mul_add]
    rw [mul_left_comm 2]
    exact mul_lt_mul_of_pos_left (negative_mid hn hs hc hd hne k) (neg_pos.mpr hu)
  simp only [charge,max_eq_left hu.le,max_eq_right (neg_nonpos.mpr hu.le),
    zero_mul,add_zero,←mul_add]
  rw [mul_left_comm 2,show -((c+d)/2)=(-c+ -d)/2 by ring]
  exact mul_lt_mul_of_pos_left
    (price_mid (by omega) hs (YJ.flip hc) (YJ.flip hd) (neg_injective.ne hne)) hu

end Planar.BCY
