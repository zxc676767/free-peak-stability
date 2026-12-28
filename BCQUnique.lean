import BCQDual
import BCYResult
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


theorem unique (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hp : 0<value (bill s l h g m)) :
    ∃! c, c∈Ioo (-1:ℝ) 1 ∧ best (bill s l h g m) c=value (bill s l h g m) := by
  obtain ⟨⟨b,x,hx⟩,c,hc,he⟩ := saddle (marked hn hs hm l h g)
  let y := g-shift l h b x
  have hh (t) : bill s l h g m t b x=game n s h m t y := bill_cost s l h g m t b x
  have hu (t) (ht : t∈Ioo (-1:ℝ) 1) := (hh t).symm.trans_le (hx t ht)
  have eq (t) (ht : t∈Ioo (-1:ℝ) 1) (hv : best (bill s l h g m) t=value (bill s l h g m)) :
      game n s h m t y=value (bill s l h g m) :=
    le_antisymm (hu t ht) (hv.symm.trans_le ((BCL.inf_le hn hs ht hm g b x).trans_eq (hh t)))
  refine ⟨c,⟨hc,he⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  have hd'' := eq d hd hd'
  exact BCY.unique hn hs hm h y hd hc (hp.trans_eq hd''.symm)
    (hd''.trans (eq c hc he).symm) (fun t ht => (hu t ht).trans_eq hd''.symm)

end Planar.BCQ
