import ORPoly
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

theorem diagonal (P : ℕ → ℝ → Prop) (h : ∀ ε>0, ∀ᶠ j in atTop, P j ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ j in atTop, P j (e j) := by
  let r := fun i : ℕ => 1/((i:ℝ)+1)
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q := fun (j i : ℕ) => P j (r i)
  let l := fun j : ℕ => Nat.findGreatest (q j) j
  have hu : Tendsto l atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop i, h (r i) (by unfold r; positivity)] with j hj hp
    exact Nat.le_findGreatest hj (show q j i from hp)
  refine ⟨r ∘ l,hl.comp hu,?_⟩
  filter_upwards [h (r 0) (by unfold r; positivity)] with j hj
  exact Nat.findGreatest_spec (Nat.zero_le j) (show q j 0 from hj)

/-- Draw a family of actual data, with arbitrary valid fillers at the
finitely many exceptional indices. -/
theorem choose_eventual {α : Type*} (P : ℕ → α → Prop)
    (h : ∀ᶠ j in atTop, ∃ x, P j x) : ∃ X : ℕ → α, ∀ᶠ j in atTop, P j (X j) := by
  obtain ⟨_,x,_⟩ := h.exists
  have pick (j) : ∃ y, (∃ z, P j z) → P j y := by
    by_cases hp : ∃ y, P j y
    · exact ⟨hp.choose,fun _ => hp.choose_spec⟩
    exact ⟨x,fun hy => (hp hy).elim⟩
  choose X hX using pick
  exact ⟨X,h.mono hX⟩

end Planar.OR
