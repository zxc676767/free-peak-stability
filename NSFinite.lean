import NSCost
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

/-- Both optimizations range over finite lists of affine constraints.
No common bound on the lengths of the lists is imposed. -/
def game (n : ℕ) (s ε : ℝ) :=
  sSup (insert 0 {x | ∃ K : ℝ → Set (Space n), Flow K ∧ NR.Planes K ∧
    energy s K ≤ ε ∧ price s K = x})

theorem game_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) : game n s = polyMod n s := by
  ext ε
  unfold game polyMod values
  congr 2
  ext x
  constructor
  · rintro ⟨K,hK,hP,hE,hD⟩
    exact ⟨K,hK,hP,(parameters hn hs hK).2.2.le.trans hE,(price_eq hn hs hK).trans hD⟩
  · rintro ⟨K,hK,hP,hE,hD⟩
    exact ⟨K,hK,hP,(parameters hn hs hK).2.2.ge.trans hE,(price_eq hn hs hK).symm.trans hD⟩

theorem plane_reduction (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (c : ℝ) :
    let F := normalized (FP.modulus n s)
    let G := normalized (game n s)
    (Above F c ↔ Above G c) ∧ (Below F c ↔ Below G c) ∧
    (Tendsto F (𝓝[>] (0:ℝ)) (𝓝 c) ↔ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 c)) := by
  rw [game_eq hn hs]
  exact finite_endpoints hn hs c

theorem sharp_bound_iff (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (c : ℝ) :
    (ceiling n s u v ≤ c ↔ Above (normalized (game n s)) c) ∧
    (c ≤ NC.floor n s u v ↔ Below (normalized (game n s)) c) := by
  obtain ⟨_,_,hl,hu,ha,hb⟩ := NC.bounds hn hs h
  obtain ⟨h₁,h₂,_⟩ := plane_reduction (by omega) hs c
  rw [←h₁,←h₂]
  exact ⟨⟨fun hc b hx => hu b (hc.trans_lt hx),ha c⟩,
    ⟨fun hc b hx => hl b (hx.trans_le hc),hb c⟩⟩
end Planar.NS
