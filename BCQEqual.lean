import BCQCore
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}

variable {f : ℝ → ℝ → Space (n+1) → ℝ}

theorem saddle (hf : Solved f) :
    (∃ β x, optimal f β x) ∧ ∃ c∈Ioo (-1:ℝ) 1, best f c=value f := by
  obtain ⟨b,x,hb⟩ := hf.1.1
  obtain ⟨c,hc,hm⟩ := hf.2
  refine ⟨⟨b,x,hb⟩,c,hc,le_antisymm ?_ (le_ciInf fun b => le_ciInf (hm b))⟩
  have hh : ∀ b, value f ≤ ⨅ x, f c b x := fun b => le_ciInf (hm b)
  exact (ciInf_le (show BddBelow (range (fun β => ⨅ x, f c β x)) from ⟨value f, by rintro _ ⟨u,rfl⟩;exact hh u⟩) b).trans
    ((ciInf_le (show BddBelow (range (f c b)) from ⟨value f, by rintro _ ⟨u,rfl⟩;exact hm b u⟩) x).trans (hb c hc))

theorem monotone (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (h₁ : Solved (plain s l h g m)) (h₂ : Solved (bill s l h g m)) :
    value (plain s l h g m) ≤ value (bill s l h g m) := by
  obtain ⟨b,x,hb⟩ := h₂.1.1
  exact h₁.1.2 ⟨b,x,fun c hc => (comparison hn hs hc hm g b x).1.trans (hb c hc)⟩

theorem same_fit (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (h₁ : Solved (plain s l h g m)) (β : ℝ) (x : Space (n+1)) :
    (∀ c∈Ioo (-1:ℝ) 1, bill s l h g m c β x ≤ value (plain s l h g m)) ↔
      optimal (plain s l h g m) β x ∧ Safe l h g m β x := by
  constructor
  · intro hh
    obtain ⟨c,hc,hb⟩ := h₁.2
    have hl := comparison (l:=l) (h:=h) hn hs hc hm g β x
    exact ⟨fun t ht => (comparison hn hs ht hm g β x).1.trans (hh t ht),
      hl.2.mp (le_antisymm ((hh c hc).trans (hb β x)) hl.1)⟩
  rintro ⟨hx,hz⟩ c hc
  exact ((comparison hn hs hc hm g β x).2.mpr hz).trans_le (hx c hc)

theorem equal (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (h₁ : Solved (plain s l h g m)) (h₂ : Solved (bill s l h g m)) :
    value (bill s l h g m) = value (plain s l h g m) ↔
      ∃ β x, optimal (plain s l h g m) β x ∧ Safe l h g m β x := by
  constructor
  · intro he
    obtain ⟨b,u,hu⟩ := h₂.1.1
    exact ⟨b,u,(same_fit hn hs hm h₁ b u).mp (fun c hc => (hu c hc).trans_eq he)⟩
  rintro ⟨b,u,hh⟩
  exact le_antisymm (h₂.1.2 ⟨b,u,(same_fit hn hs hm h₁ b u).mpr hh⟩)
    (monotone hn hs hm h₁ h₂)

theorem strict (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i,0≤m i)
    (h₁ : Solved (plain s l h g m)) (h₂ : Solved (bill s l h g m)) :
    value (plain s l h g m) < value (bill s l h g m) ↔
      ∀ β x, optimal (plain s l h g m) β x →
        ∃ i, 0<m i ∧ h i=0 ∧ g i-l i x-β*h i<0 := by
  rw [lt_iff_le_and_ne,and_iff_right (monotone hn hs hm h₁ h₂),ne_comm,Ne,
    equal hn hs hm h₁ h₂]
  unfold Safe
  push_neg
  rfl

end Planar.BCQ
