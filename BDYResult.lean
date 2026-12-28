import BDYBase
import BCSShift

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BDY
open Dimension NP BCL YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h k g m a : ι → ℝ} {x : Space (n+1)}

/-- The same certificate pairs against every test velocity. It saturates
the objective at the chosen data g, even if some masses vanish. -/
theorem dual (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (k g : ι → ℝ) :
    ∃ a, Certificate s l h k m c a ∧
      (∑ i, m i*a i*g i) = value s l h k g m c := by
  let P := price (n+1) s (-c)
  let N := fun i => negPrice (n+1) s c (k i)
  have hd : ∀ y∈residuals l h g, value s l h k g m c ≤ cost P N m y := by
    rintro _ ⟨β,x,rfl⟩
    exact inf_le hn hs hc hm k g β x
  obtain ⟨hp,hn'⟩ := prices hn hs hc
  have hv : ∀ i, 0≤N i := fun i => hn' (k i)
  obtain ⟨L,hl,hb⟩ := support (cost_nonneg hp hv hm) (cost_continuous P N m)
    (cost_hom P N m) (cost_add hp hv hm) (residual_convex l h g) hd
  obtain ⟨a,ha,he⟩ := coefficients hp hv hm L hl
  have ht : Certificate s l h k m c a := ⟨ha,balances hb he⟩
  have hg : g∈residuals l h g := by
    refine ⟨0,0,?_⟩
    ext i
    simp [shift]
  exact ⟨a,ht,le_antisymm (bound_inf hm ht g) ((hb g hg).trans_eq (he g))⟩

theorem maximum (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (k g : ι → ℝ) :
    IsGreatest {y : ℝ | ∃ a, Certificate s l h k m c a ∧ (∑ i, m i*a i*g i)=y}
      (value s l h k g m c) := by
  refine ⟨dual hn hs hc hm k g,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact bound_inf hm ha g

theorem attained (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (k g : ι → ℝ) :
    ∃ β x, BCT.game n s k m c (g-shift l h β x)=value s l h k g m c := by
  have hp := price_pos (show 0<n+1 by omega) hs (YJ.flip hc)
  have hq (i) : 0<negPrice (n+1) s c (k i) := by
    have hh := price_pos (show 0<n+1 by omega) hs hc
    rw [negPrice]
    split
    · exact hh.trans (IDE.premium hn hs hc)
    exact hh
  obtain ⟨β,x,hx⟩ := BCS.residual_minimum hp hq hm l h g
  exact ⟨β,x,le_antisymm (le_ciInf fun b => le_ciInf (hx b)) (inf_le hn hs hc hm k g β x)⟩

end Planar.BDY
