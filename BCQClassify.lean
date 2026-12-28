import BCJResult
import BCQDual
import BCRResult
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}

variable {a₀ : ι → ℝ}

theorem classify (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (ha : Certificate s l h m c a₀)
    (he : (∑ i,m i*a₀ i*g i)=value (bill s l h g m)) (b : ℝ) (x : Space (n+1)) :
    optimal (bill s l h g m) b x ↔
      (∀ i, 0<m i →
        (0<g i-l i x-b*h i → a₀ i=price (n+1) s (-c)) ∧
        (g i-l i x-b*h i<0 → a₀ i= -negPrice (n+1) s c (h i))) ∧
      BCJ.slope n s h m c (g-shift l h b x)=0 := by
  rw [←BCR.equality hm ha g b x,he,←BCJ.stationary hn hs hm hc]
  have hh (t) : game n s h m t (g-shift l h b x) = bill s l h g m t b x :=
    (bill_cost s l h g m t b x).symm
  simp_rw [hh]
  constructor
  · intro hx
    have hh' := le_antisymm (hx c hc) (he.symm.trans_le (bound hm ha g b x))
    exact ⟨hh',fun t ht => (hx t ht).trans_eq hh'.symm⟩
  rintro ⟨hu,hv⟩ t ht
  exact (hv t ht).trans_eq hu

end Planar.BCQ
