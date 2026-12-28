import ORCentering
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

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

def relaxed (X : Set (Space (m+2))) (f : Dir (m+2) → ℝ) :=
  sSup {E | Moving X 0 2 f E}

/-- The existence of a normalized comparison sequence with finite
second-order deficit ensures the relaxed value is finite and exact. -/
theorem attain (h : Aligned X S T H δ f) :
    0≤relaxed X f ∧ Exact X 0 2 f (relaxed X f) := by
  let I := {E | Moving X 0 2 f E}
  have h₀ : 0∈I := by
    intro c hc
    refine ⟨1,zero_lt_one,?_⟩
    intro Y Z W hy hz hw _ _ _
    exact hc.le.trans (OQ.positive hy hz hw)
  obtain ⟨D,hD,hd⟩ := h.deficit
  have hi : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hb : BddAbove I := by
    refine ⟨D / factor m (1/2),?_⟩
    intro b hE
    rw [le_div_iff₀' (factor_pos m hi)]
    by_contra! he
    obtain ⟨j,hj⟩ := (sharp h hE hi he).exists
    have hm : ON.segment (S j) (T j) (1/2)=H j :=
      ((h.midpoint j).trans (mid_segment _ _)).symm
    rw [ON.excess,hm,lt_div_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) (h.pos j)))] at hj
    linarith only [hj,hd j,mul_nonneg hD.le (sq_nonneg (δ j))]
  have hi' : I.Nonempty := ⟨0,h₀⟩
  refine ⟨le_csSup hb h₀,?_,?_⟩
  · intro c hc
    obtain ⟨b,hb',hc'⟩ := exists_lt_of_lt_csSup hi' (show c<sSup I from hc)
    exact hb' c hc'
  intro b hb' hm
  exact (not_le_of_gt hb') (le_csSup hb (show b∈I from hm))

end Planar.OR
