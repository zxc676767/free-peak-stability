import BBXBase
import IDEOpt

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BCL
open Dimension NP YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ} {x : Space (n+1)}


def negPrice (n : ℕ) (s c u : ℝ) :=
  if u=0 then priceStar n s c else price n s c

def bill (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c β : ℝ) (x : Space (n+1)) :=
  ∑ i, m i * (if h i=0 then BBX.contact (n+1) s c (g i-l i x-β*h i)
    else BBX.ordinary (n+1) s c (g i-l i x-β*h i))

def Certificate (s : ℝ) (l : ι → Dual (n+1)) (h m : ι → ℝ) (c : ℝ) (a : ι → ℝ) : Prop :=
  (∀ i, a i ∈ Icc (-negPrice (n+1) s c (h i)) (price (n+1) s (-c))) ∧
  (∀ x, ∑ i, m i*a i*l i x=0) ∧ ∑ i, m i*a i*h i=0

def charge (P N u : ℝ) := max u 0 * P + max (-u) 0 * N

def cost (P : ℝ) (N m y : ι → ℝ) := ∑ i, m i * charge P (N i) (y i)

def shift (l : ι → Dual (n+1)) (h : ι → ℝ) (β : ℝ) (x : Space (n+1)) :=
  fun i => l i x + β*h i

theorem bill_cost (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c β : ℝ)
    (x : Space (n+1)) :
    bill s l h g m c β x = cost (price (n+1) s (-c)) (fun i => negPrice (n+1) s c (h i))
      m (g-shift l h β x) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,shift,sub_add_eq_sub_sub,negPrice,charge,BBX.contact,BBX.ordinary]
  split <;> rfl

theorem prices (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    0 ≤ price (n+1) s (-c) ∧ ∀ u, 0 ≤ negPrice (n+1) s c u := by
  have hp := price_pos (show 0<n+1 by omega) hs hc
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨by linarith only [hc.2],by linarith only [hc.1]⟩
  refine ⟨(price_pos (by omega) hs hc').le,fun u => ?_⟩
  rw [negPrice]
  split
  · exact (hp.trans (IDE.premium hn hs hc)).le
  exact hp.le

theorem charge_bound {P N b : ℝ} (hb : b∈Icc (-N) P) (u : ℝ) : b*u ≤ charge P N u := by
  unfold charge
  rcases le_total u 0 with hh|hh
  · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),zero_mul,zero_add]
    exact (mul_le_mul_of_nonpos_right hb.1 hh).trans_eq (by ring)
  rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),zero_mul,add_zero]
  exact (mul_le_mul_of_nonneg_right hb.2 hh).trans_eq (mul_comm _ _)

theorem bound (hm : ∀ i, 0≤m i) (ha : Certificate s l h m c a)
    (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    ∑ i, m i*a i*g i ≤ bill s l h g m c β x := by
  rw [bill_cost]
  have he : ∑ i, m i*a i*g i = ∑ i, m i*(a i*(g-shift l h β x) i) := by
    simp only [shift,Pi.sub_apply,mul_sub,mul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,←mul_assoc]
    have he' : ∑ i, m i*a i*β*h i = β*(∑ i, m i*a i*h i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [ha.2.1,he',ha.2.2,mul_zero,zero_add,sub_zero]
  rw [he]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (charge_bound (ha.1 i) _) (hm i))

theorem zero_cert (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (l : ι → Dual (n+1)) (h m : ι → ℝ) : Certificate s l h m c 0 := by
  obtain ⟨hp,hn'⟩ := prices hn hs hc
  exact ⟨fun i => ⟨neg_nonpos.mpr (hn' _),hp⟩,by simp,by simp⟩

theorem nonneg (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    0 ≤ bill s l h g m c β x := by
  simpa only [Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero]
    using bound hm (zero_cert hn hs hc l h m) g β x

end Planar.BCL