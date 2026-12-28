import BCQDual
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCV
open Dimension NP YH ICZ BCL BCS BCQ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
    {l : ι → Dual (n+1)} {h g m : ι → ℝ} {x : Space (n+1)}


/-- Only one optimal marked price is needed. Its endpoint difference
controls contact mass throughout every near-optimal ordinary sublevel. -/
theorem estimate (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    ∃ c∈Ioo (-1:ℝ) 1, ∀ b x,
      value (bill s l h g m) ≤ plain s l h g m c b x +
        contactMass l h g m b x*(priceStar (n+1) s c-price (n+1) s c) := by
  obtain ⟨c,hc,he⟩ := (marked hn hs hm l h g).2
  refine ⟨c,hc,?_⟩
  intro b x
  rw [←exact_difference s l h g m c b x,add_sub_cancel]
  exact he b x

theorem robust (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (l : ι → Dual (n+1)) (h g : ι → ℝ) :
    value (plain s l h g m)<value (bill s l h g m) ↔
      ∃ δ>0, ∀ b x,
        (∀ c∈Ioo (-1:ℝ) 1, plain s l h g m c b x ≤ value (plain s l h g m)+δ) →
        δ≤contactMass l h g m b x := by
  constructor
  · intro hlt
    obtain ⟨c,hc,he⟩ := estimate hn hs hm l h g
    let p := priceStar (n+1) s c-price (n+1) s c
    have hp : 0<p := sub_pos.mpr (IDE.premium hn hs hc)
    let δ := (value (bill s l h g m)-value (plain s l h g m))/(1+p)
    have hd : 0<δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hh : δ*(1+p)=value (bill s l h g m)-value (plain s l h g m) :=
      div_mul_cancel₀ _ (by positivity)
    refine ⟨δ,hd,?_⟩
    intro b x hb
    have hi : value (bill s l h g m) ≤ plain s l h g m c b x +
        contactMass l h g m b x*p := he b x
    exact le_of_mul_le_mul_right (by linarith only [hh,hb c hc,hi]) hp
  rintro ⟨δ,hd,hδ⟩
  have ho := ordinary hn hs hm l h g
  have hb := marked hn hs hm l h g
  refine (BCQ.monotone hn hs hm ho hb).lt_of_ne ?_
  intro he
  obtain ⟨b,x,hx,hz⟩ := (BCQ.equal hn hs hm ho hb).mp he.symm
  have hh := hδ b x (fun c hc => (hx c hc).trans (le_add_of_nonneg_right hd.le))
  exact not_le_of_gt hd (hh.trans_eq ((no_contact hm b x).mpr hz))

end Planar.BCV
