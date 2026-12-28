import BCSShift
import BCLDrift
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCS
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β P C : ℝ}
  {l : ι → Dual (n+1)} {h g m N y : ι → ℝ} {x : Space (n+1)}


def plain (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c β : ℝ) (x : Space (n+1)) :=
  ∑ i, m i * BBX.ordinary (n+1) s c (g i-l i x-β*h i)

theorem plain_cost (s : ℝ) (l : ι → Dual (n+1)) (h g m : ι → ℝ) (c β : ℝ)
    (x : Space (n+1)) :
    plain s l h g m c β x = cost (price (n+1) s (-c)) (fun _ => price (n+1) s c)
      m (g-shift l h β x) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,shift,sub_add_eq_sub_sub,charge,BBX.ordinary]

theorem plain_nonneg (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    0≤plain s l h g m c β x := by
  rw [plain_cost]
  exact cost_nonneg (price_pos (by omega) hs (YJ.flip hc)).le
    (fun _ => (price_pos (by omega) hs hc).le) hm _

theorem plain_inf_le (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    (⨅ b, ⨅ u, plain s l h g m c b u) ≤ plain s l h g m c β x := by
  have hb (b) (u) : 0 ≤ plain s l h g m c b u := plain_nonneg hs hc hm g b u
  refine le_trans (ciInf_le ?_ β) (ciInf_le ?_ x)
  · refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact le_ciInf (hb b)
  refine ⟨0,?_⟩
  rintro _ ⟨u,rfl⟩
  exact hb β u

theorem plain_attained (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    ∃ β x, plain s l h g m c β x = ⨅ b, ⨅ u, plain s l h g m c b u := by
  obtain ⟨β,x,hx⟩ := residual_minimum (price_pos (by omega) hs (YJ.flip hc))
    (fun _ => price_pos (by omega) hs hc) hm l h g
  refine ⟨β,x,le_antisymm (le_ciInf fun b => le_ciInf fun u => ?_)
    (plain_inf_le hs hc hm g β x)⟩
  rw [plain_cost,plain_cost]
  exact hx b u

theorem bill_attained (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    ∃ β x, bill s l h g m c β x = ⨅ b, ⨅ u, bill s l h g m c b u := by
  have hh (i : ι) : 0<negPrice (n+1) s c (h i) := by
    have hp := price_pos (by omega) hs hc
    rw [negPrice]
    split
    · exact hp.trans (IDE.premium hn hs hc)
    exact hp
  obtain ⟨β,x,hx⟩ := residual_minimum (price_pos (by omega) hs (YJ.flip hc)) hh hm l h g
  refine ⟨β,x,le_antisymm (le_ciInf fun b => le_ciInf fun u => ?_)
    (BCL.inf_le hn hs hc hm g β x)⟩
  rw [bill_cost,bill_cost]
  exact hx b u

end Planar.BCS
