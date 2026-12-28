import BDSRows
import BCQClassify
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Dimension NP Ref XT YH ICZ BCL BCT BCQ
variable {n : ℕ} {s c b : ℝ} {ι : Type*} [Fintype ι]
  {l : ι → Dual (n+1)} {m h r g : ι → ℝ} {x : Space (n+1)}


theorem balanced (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : BCJ.slope n s h m c r=0) :
    Pay (n+1) s (fun X => ∑ i, m i*gain (n+1) s c (h i) (r i) X)
      (game n s h m c r/2) ∧
    Pay (n+1) s (fun X => ∑ i, m i*loss (n+1) s c (h i) (r i) X)
      (game n s h m c r/2) := by
  have hi := total (fun i => signed hn hs hc (h i) (r i)) m
  have hj := total (fun i => absolute hn hs hc (h i) (r i)) m
  have h₀ : ∑ i, m i*drift (n+1) s c (h i) (r i) = 0 := hb
  have he : (∑ i, m i*(amount (n+1) s c (h i) (r i)-c*drift (n+1) s c (h i) (r i))) =
      game n s h m c r := by
    have hh (i : ι) : m i*(c*drift (n+1) s c (h i) (r i)) =
        c*(m i*drift (n+1) s c (h i) (r i)) := mul_left_comm _ _ _
    simp only [mul_sub,Finset.sum_sub_distrib,hh,←Finset.mul_sum,h₀,mul_zero,sub_zero]
    rfl
  rw [he] at hj
  rw [h₀] at hi
  simp only [mul_sub,Finset.sum_sub_distrib] at hi
  simp only [mul_add,Finset.sum_add_distrib] at hj
  simpa only [sub_zero,add_zero] using split hj hi

theorem normalized (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1)
    (hx : optimal (bill s l h g m) b x)
    (he : bill s l h g m c b x = value (bill s l h g m)) :
    let r := fun i => g i-l i x-b*h i
    Pay (n+1) s (fun X => ∑ i, m i*gain (n+1) s c (h i) (r i) X)
      (value (bill s l h g m)/2) ∧
    Pay (n+1) s (fun X => ∑ i, m i*loss (n+1) s c (h i) (r i) X)
      (value (bill s l h g m)/2) := by
  intro r
  have hr : r=g-shift l h b x := by ext i;simp only [r,shift,Pi.sub_apply,sub_add_eq_sub_sub]
  have ht (d : ℝ) : game n s h m d r = bill s l h g m d b x := by
    rw [hr]
    exact (bill_cost s l h g m d b x).symm
  have hb := (BCJ.stationary hn hs hm hc h r).mp (by
    intro d hd
    rw [ht,ht,he]
    exact hx d hd)
  rw [←he,←ht]
  exact balanced hn hs hc hb

end Planar.BDS
