import BCSAttain
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCS
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β P C : ℝ}
  {l : ι → Dual (n+1)} {h g m N y : ι → ℝ} {x : Space (n+1)}


def Safe (l : ι → Dual (n+1)) (h g m : ι → ℝ) (β : ℝ) (x : Space (n+1)) :=
  ∀ i, 0<m i → h i=0 → 0≤g i-l i x-β*h i

def contactMass (l : ι → Dual (n+1)) (h g m : ι → ℝ) (β : ℝ) (x : Space (n+1)) :=
  ∑ i, if h i=0 then m i*max (-(g i-l i x-β*h i)) 0 else 0

theorem exact_difference (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ)
    (c β : ℝ) (x : Space (n+1)) :
    bill s l h g m c β x - plain s l h g m c β x =
      contactMass l h g m β x*(priceStar (n+1) s c-price (n+1) s c) := by
  rw [bill,plain,contactMass,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : h i=0
  · rw [if_pos hh,if_pos hh,BBX.contact,BBX.ordinary]
    ring
  rw [if_neg hh,if_neg hh,sub_self,zero_mul]

theorem contact_nonneg (hm : ∀ i, 0≤m i) (β : ℝ) (x : Space (n+1)) :
    0≤contactMass l h g m β x := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (hm i) (le_max_right _ _)
  exact le_rfl

theorem no_contact (hm : ∀ i, 0≤m i) (β : ℝ) (x : Space (n+1)) :
    contactMass l h g m β x=0 ↔ Safe l h g m β x := by
  rw [contactMass,Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h₀ i hi hh
      have hv := h₀ i (Finset.mem_univ i)
      rw [if_pos hh] at hv
      exact neg_nonpos.mp ((le_max_left _ _).trans_eq ((mul_eq_zero.mp hv).resolve_left hi.ne'))
    intro hs i _
    split
    · rename_i hh
      rcases (hm i).eq_or_lt with he|he
      · rw [←he,zero_mul]
      rw [max_eq_right (neg_nonpos.mpr (hs i he hh)),mul_zero]
    rfl
  intro i _
  split
  · exact mul_nonneg (hm i) (le_max_right _ _)
  exact le_rfl

theorem comparison (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    plain s l h g m c β x ≤ bill s l h g m c β x ∧
    (bill s l h g m c β x = plain s l h g m c β x ↔ Safe l h g m β x) := by
  have hp := sub_pos.mpr (IDE.premium hn hs hc)
  rw [←sub_nonneg,←sub_eq_zero,exact_difference,mul_eq_zero,
    or_iff_left hp.ne',no_contact hm]
  exact ⟨mul_nonneg (contact_nonneg hm β x) hp.le,Iff.rfl⟩

end Planar.BCS
