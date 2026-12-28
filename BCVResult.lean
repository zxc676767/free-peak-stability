import BCVRobust
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCV
open Dimension NP YH ICZ BCL BCS BCQ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
    {l : ι → Dual (n+1)} {h g m : ι → ℝ} {x : Space (n+1)}


theorem plain_zero_fit (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (hx : plain s l h g m c β x ≤ 0) :
    ∀ i, 0<m i → g i-l i x-β*h i=0 := by
  rw [plain_cost,←cost_weighted hm] at hx
  have hb := bounded (price_pos (by omega) hs (YJ.flip hc))
    (fun _ => price_pos (by omega) hs hc) hx
  intro i hi
  have he := hb i (mem_univ i)
  simp only [mem_Icc,zero_div,neg_zero,Pi.mul_apply,Pi.sub_apply,shift,sub_add_eq_sub_sub] at he
  exact (mul_eq_zero.mp (le_antisymm he.2 he.1)).resolve_left hi.ne'

theorem exact_fit (hm : ∀ i, 0≤m i) (hy : ∀ i, 0<m i → g i-l i x-β*h i=0)
    (s c : ℝ) : bill s l h g m c β x=0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases (hm i).eq_or_lt with h₀|h₀
  · rw [←h₀,zero_mul]
  simp [hy i h₀,BBX.contact,BBX.ordinary]

theorem zero (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    value (bill s l h g m)=0 ↔ ∃ b x, ∀ i, 0<m i → g i-l i x-b*h i=0 := by
  have hM := marked hn hs hm l h g
  obtain ⟨b,x,hx⟩ := hM.1.1
  have hc : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  constructor
  · intro he
    refine ⟨b,x,plain_zero_fit hs hm hc ?_⟩
    exact (comparison hn hs hc hm g b x).1.trans ((hx 0 hc).trans_eq he)
  rintro ⟨d,u,hu⟩
  exact le_antisymm (hM.1.2 ⟨d,u,fun c _ => (exact_fit hm hu s c).le⟩)
    ((BCL.nonneg hn hs hc hm g b x).trans (hx 0 hc))

end Planar.BCV
