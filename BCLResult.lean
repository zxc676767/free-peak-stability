import BCLCost
import BCLDrift

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BCL
open Dimension NP YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ} {x : Space (n+1)}


theorem bound_inf (hm : ∀ i, 0≤m i) (ha : Certificate s l h m c a) (g : ι → ℝ) :
    (∑ i, m i*a i*g i) ≤ ⨅ β, ⨅ x, bill s l h g m c β x := by
  exact le_ciInf (fun β => le_ciInf (bound hm ha g β))

/-- At any fixed balancing parameter a single feasible dual certificate
attains the infimum over all translations and changes of peak. Zero-area
indices are allowed and need no separate nondegeneracy hypothesis. -/
theorem dual (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    ∃ a, Certificate s l h m c a ∧
      (∑ i, m i*a i*g i) = ⨅ β, ⨅ x, bill s l h g m c β x := by
  let d := ⨅ β, ⨅ x, bill s l h g m c β x
  let P := price (n+1) s (-c)
  let N := fun i => negPrice (n+1) s c (h i)
  have hd : ∀ y∈residuals l h g, d ≤ cost P N m y := by
    rintro _ ⟨β,x,rfl⟩
    exact (inf_le (l:=l) (h:=h) hn hs hc hm g β x).trans_eq (bill_cost s l h g m c β x)
  obtain ⟨hp,hn'⟩ := prices hn hs hc
  have hv : ∀ i, 0≤N i := fun i => hn' (h i)
  obtain ⟨L,hl,hb⟩ := support (cost_nonneg hp hv hm) (cost_continuous P N m)
    (cost_hom P N m) (cost_add hp hv hm) (residual_convex l h g) hd
  obtain ⟨a,ha,he⟩ := coefficients hp hv hm L hl
  have ht : Certificate s l h m c a := ⟨ha,balances hb he⟩
  have hg : g∈residuals l h g := by
    refine ⟨0,0,?_⟩
    ext i
    simp [shift]
  exact ⟨a,ht,le_antisymm (bound_inf hm ht g) ((hb g hg).trans_eq (he g))⟩

theorem maximum (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    IsGreatest {(y : ℝ) | ∃ a, Certificate s l h m c a ∧ (∑ i, m i*a i*g i)=y}
      (⨅ β, ⨅ x, bill s l h g m c β x) := by
  refine ⟨dual hn hs hc hm g,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact bound_inf hm ha g

end Planar.BCL