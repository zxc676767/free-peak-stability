import BCQEqual
import BCQSolve
import BCLResult
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


theorem lower (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    {a : ι → ℝ} (hc : c∈Ioo (-1:ℝ) 1) (ha : Certificate s l h m c a) (g : ι → ℝ) :
    ∑ i,m i*a i*g i ≤ value (bill s l h g m) := by
  obtain ⟨b,x,hx⟩ := (marked hn hs hm l h g).1.1
  exact (bound hm ha g b x).trans (hx c hc)

theorem dual (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    IsGreatest {z : ℝ | ∃ c∈Ioo (-1:ℝ) 1, ∃ a, Certificate s l h m c a ∧
      (∑ i,m i*a i*g i)=z} (value (bill s l h g m)) := by
  obtain ⟨c,hc,he⟩ := (saddle (marked hn hs hm l h g)).2
  obtain ⟨a,ha,hh⟩ := BCL.dual (l:=l) (h:=h) hn hs hc hm g
  refine ⟨⟨c,hc,a,ha,hh.trans he⟩,?_⟩
  rintro _ ⟨d,hd,y,hy,rfl⟩
  exact lower hn hs hm hd hy g

theorem test (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    value (plain s l h g m) < value (bill s l h g m) ↔
    ∃ c∈Ioo (-1:ℝ) 1, ∃ a, Certificate s l h m c a ∧
      value (plain s l h g m) < ∑ i,m i*a i*g i := by
  constructor
  · intro hh
    obtain ⟨c,hc,a,ha,he⟩ := (dual hn hs hm l h g).1
    exact ⟨c,hc,a,ha,hh.trans_eq he.symm⟩
  rintro ⟨c,hc,a,ha,he⟩
  exact he.trans_le (lower hn hs hm hc ha g)

theorem premium (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    value (plain s l h g m) < value (bill s l h g m) ↔
      ∀ β x, optimal (plain s l h g m) β x →
        ∃ i, 0<m i ∧ h i=0 ∧ g i-l i x-β*h i<0 :=
  strict hn hs hm (ordinary hn hs hm l h g) (marked hn hs hm l h g)

end Planar.BCQ
