import BCSPremium
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCS
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β P C : ℝ}
  {l : ι → Dual (n+1)} {h g m N y : ι → ℝ} {x : Space (n+1)}


/-- For fixed price the inner optimizations have solutions, regardless
of zero areas or linear dependencies between the normals. -/
theorem attained (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    (∃ β x, plain s l h g m c β x = ⨅ b, ⨅ u, plain s l h g m c b u) ∧
    (∃ β x, bill s l h g m c β x = ⨅ b, ⨅ u, bill s l h g m c b u) :=
  ⟨plain_attained hs hc hm g,bill_attained hn hs hc hm g⟩

theorem lower (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    (⨅ β, ⨅ x, plain s l h g m c β x) ≤ ⨅ β, ⨅ x, bill s l h g m c β x :=
  le_ciInf fun β => le_ciInf fun x =>
    (plain_inf_le hs hc hm g β x).trans (comparison hn hs hc hm g β x).1

theorem classified (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) (β : ℝ) (x : Space (n+1)) :
    bill s l h g m c β x = (⨅ b, ⨅ u, plain s l h g m c b u) ↔
      plain s l h g m c β x = (⨅ b, ⨅ u, plain s l h g m c b u) ∧
      Safe l h g m β x := by
  have he := comparison (l:=l) (h:=h) hn hs hc hm g β x
  constructor
  · intro h₀
    have hi := le_antisymm (he.1.trans_eq h₀) (plain_inf_le hs hc hm g β x)
    exact ⟨hi,he.2.mp (h₀.trans hi.symm)⟩
  rintro ⟨hi,hz⟩
  exact (he.2.mpr hz).trans hi

/-- Equality requires only one ordinary minimizer avoiding all negatively
moving contact facets of positive area. -/
theorem equality (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    (⨅ β, ⨅ x, bill s l h g m c β x) = (⨅ β, ⨅ x, plain s l h g m c β x) ↔
      ∃ β x, plain s l h g m c β x = (⨅ b, ⨅ u, plain s l h g m c b u) ∧
        ∀ i, 0<m i → h i=0 → 0≤g i-l i x-β*h i := by
  constructor
  · intro he
    obtain ⟨β,x,hx⟩ := bill_attained (l:=l) (h:=h) hn hs hc hm g
    exact ⟨β,x,(classified hn hs hc hm g β x).mp (hx.trans he)⟩
  rintro ⟨β,x,hx⟩
  exact le_antisymm ((BCL.inf_le hn hs hc hm g β x).trans_eq
    ((classified hn hs hc hm g β x).mpr hx)) (lower hn hs hc hm g)

/-- A strict premium survives optimization exactly when every ordinary
minimizer has a negative residual on some contact facet of positive area. -/
theorem strict (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    (⨅ β, ⨅ x, plain s l h g m c β x) < (⨅ β, ⨅ x, bill s l h g m c β x) ↔
      ∀ β x, plain s l h g m c β x = (⨅ b, ⨅ u, plain s l h g m c b u) →
        ∃ i, 0<m i ∧ h i=0 ∧ g i-l i x-β*h i<0 := by
  have hl := lower (l:=l) (h:=h) hn hs hc hm g
  rw [lt_iff_le_and_ne,and_iff_right hl,ne_comm,Ne,equality hn hs hc hm g]
  push_neg
  rfl


/-- In the strict case the obstruction persists on an entire sublevel
of the ordinary problem, even if its optimizers are unbounded. -/
theorem robust (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : ∀ i, 0≤m i) (g : ι → ℝ) :
    (⨅ β, ⨅ x, plain s l h g m c β x) < (⨅ β, ⨅ x, bill s l h g m c β x) ↔
      ∃ δ>0, ∀ β x,
        plain s l h g m c β x ≤ (⨅ b, ⨅ u, plain s l h g m c b u)+δ →
        δ ≤ contactMass l h g m β x := by
  let M := ⨅ b, ⨅ u, bill s l h g m c b u
  let O := ⨅ b, ⨅ u, plain s l h g m c b u
  let p := priceStar (n+1) s c-price (n+1) s c
  have hp : 0<p := sub_pos.mpr (IDE.premium hn hs hc)
  constructor
  · intro hlt
    let δ := (M-O)/(1+p)
    have hd : 0<δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have he : δ*(1+p)=M-O := div_mul_cancel₀ _ (by positivity)
    refine ⟨δ,hd,?_⟩
    intro β x hx
    have hh : M ≤ bill s l h g m c β x := BCL.inf_le hn hs hc hm g β x
    have hd' : bill s l h g m c β x-plain s l h g m c β x =
        contactMass l h g m β x*p := exact_difference s l h g m c β x
    change plain s l h g m c β x ≤ O+δ at hx
    exact le_of_mul_le_mul_right (by linarith only [he,hh,hd',hx]) hp
  rintro ⟨δ,hd,hδ⟩
  refine (lower hn hs hc hm g).lt_of_ne ?_
  intro he
  obtain ⟨β,x,hx,hz⟩ := (equality hn hs hc hm g).mp he.symm
  have hh := hδ β x (hx.trans_le (le_add_of_nonneg_right hd.le))
  exact not_le_of_gt hd (hh.trans_eq ((no_contact hm β x).mpr hz))

end Planar.BCS

