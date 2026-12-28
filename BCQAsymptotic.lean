import BCKResult
import BCQClassify
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}

variable {a₀ : ι → ℝ}

theorem asymptotic (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (ha : Certificate s l h m c a₀)
    (he : (∑ i,m i*a₀ i*g i)=value (bill s l h g m)) (b : ℕ → ℝ) (x : ℕ → Space (n+1)) :
    (∀ ε>0, ∀ᶠ j in atTop, ∀ t∈Ioo (-1:ℝ) 1,
      bill s l h g m t (b j) (x j) ≤ value (bill s l h g m)+ε) ↔
      (∀ i, 0<m i →
        (a₀ i<price (n+1) s (-c) →
          Tendsto (fun j => max (g i-l i (x j)-b j*h i) 0) atTop (𝓝 0)) ∧
        (-negPrice (n+1) s c (h i)<a₀ i →
          Tendsto (fun j => max (-(g i-l i (x j)-b j*h i)) 0) atTop (𝓝 0))) ∧
      Tendsto (fun j => BCJ.slope n s h m c (g-shift l h (b j) (x j))) atTop (𝓝 0) := by
  let V := value (bill s l h g m)
  let y := fun j => g-shift l h (b j) (x j)
  have hh (t j) : bill s l h g m t (b j) (x j)=game n s h m t (y j) :=
    bill_cost s l h g m t (b j) (x j)
  rw [←BCR.asymptotic hm ha g b x,he]
  simp_rw [hh]
  constructor
  · intro hu
    have ht : Tendsto (fun j => game n s h m c (y j)) atTop (𝓝 V) := by
      rw [tendsto_order]
      constructor
      · intro u h'
        exact Eventually.of_forall fun j => h'.trans_le
          (he.symm.trans_le ((bound hm ha g (b j) (x j)).trans_eq (hh c j)))
      intro u h'
      obtain ⟨v,hv,hv'⟩ := exists_between h'
      filter_upwards [hu _ (sub_pos.mpr hv)] with j hj
      exact (hj c hc).trans_lt (by change V+(v-V)<u; rwa [add_sub_cancel])
    exact ⟨by simpa only [sub_self] using ht.sub_const V,
      (BCK.slope_iff hn hs hm hc h y ht).mp hu⟩
  rintro ⟨hi,hd⟩
  have ht := hi.add_const V
  simp only [zero_add,sub_add_cancel,V] at ht
  exact (BCK.slope_iff hn hs hm hc h y ht).mpr hd

end Planar.BCQ
