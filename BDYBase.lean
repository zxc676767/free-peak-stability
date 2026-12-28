import BCLResult
import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BDY
open Dimension NP BCL YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h k g m a : ι → ℝ} {x : Space (n+1)}

/-- The price mask k (zero on contacts) is independent of the dilation
vector h. Only h occurs in the moment constraint. -/
def Certificate (s : ℝ) (l : ι → Dual (n+1)) (h k m : ι → ℝ) (c : ℝ) (a : ι → ℝ) : Prop :=
  (∀ i, a i ∈ Icc (-negPrice (n+1) s c (k i)) (price (n+1) s (-c))) ∧
  (∀ x, ∑ i, m i*a i*l i x=0) ∧ ∑ i, m i*a i*h i=0

def value (s : ℝ) (l : ι → Dual (n+1)) (h k g m : ι → ℝ) (c : ℝ) :=
  ⨅ β, ⨅ x, BCT.game n s k m c (g-shift l h β x)

theorem genuine : Certificate s l h h m c a ↔ BCL.Certificate s l h m c a := Iff.rfl

theorem true_value (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c : ℝ) :
    value s l h h g m c = ⨅ β, ⨅ x, bill s l h g m c β x := by
  simp only [value,BCT.game,bill_cost]

theorem abs_bound (ha : Certificate s l h k m c a) (i : ι) :
    |a i| ≤ max (price (n+1) s (-c)) (max (price (n+1) s c) (priceStar (n+1) s c)) := by
  refine abs_le.mpr ⟨le_trans (neg_le_neg ?_) (ha.1 i).1,(ha.1 i).2.trans (le_max_left _ _)⟩
  apply le_trans _ (le_max_right _ _)
  rw [negPrice]
  split
  · exact le_max_right _ _
  exact le_max_left _ _

theorem bound (hm : ∀ i, 0≤m i) (ha : Certificate s l h k m c a)
    (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    ∑ i, m i*a i*g i ≤ BCT.game n s k m c (g-shift l h β x) := by
  have he : ∑ i, m i*a i*g i = ∑ i, m i*(a i*(g-shift l h β x) i) := by
    simp only [shift,Pi.sub_apply,mul_sub,mul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,←mul_assoc]
    have he' : ∑ i, m i*a i*β*h i = β*(∑ i, m i*a i*h i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [ha.2.1,he',ha.2.2,mul_zero,zero_add,sub_zero]
  rw [he]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (charge_bound (ha.1 i) _) (hm i))

theorem bound_inf (hm : ∀ i, 0≤m i) (ha : Certificate s l h k m c a) (g : ι → ℝ) :
    (∑ i, m i*a i*g i) ≤ value s l h k g m c :=
  le_ciInf fun β => le_ciInf (bound hm ha g β)

theorem inf_le (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (k g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    value s l h k g m c ≤ BCT.game n s k m c (g-shift l h β x) := by
  obtain ⟨hp,hq⟩ := prices hn hs hc
  have hb (b) (y) : 0≤BCT.game n s k m c (g-shift l h b y) :=
    cost_nonneg hp (fun i => hq (k i)) hm _
  refine le_trans (ciInf_le ?_ β) (ciInf_le ?_ x)
  · refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact le_ciInf (hb b)
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact hb β y

end Planar.BDY
