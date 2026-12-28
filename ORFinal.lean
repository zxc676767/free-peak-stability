import ORRealized
import OROptimal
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

/-- Exact two-body relaxed cost with recovery in the same Aligned class.
The half-step convention matches the support difference divided by twice
the scale, used for the original midpoint compactness theorem. -/
theorem aligned_matching {η : ℕ → ℝ} (h : Aligned X S T H δ f)
    (hd : ∀ j, 0<η j) (h₀ : Tendsto η atTop (𝓝 0)) :
    0≤relaxed X f ∧
    (∀ t∈Ioo (0:ℝ) 1, ∀ a<factor m t*relaxed X f,
      ∀ᶠ j in atTop, a<ON.excess (S j) (T j) (2*δ j) t) ∧
    ∃ A B : ℕ → Set (Space (m+2)),
      Aligned X A B (halfway A B) (fun j => η j/2) f ∧
      (∀ j, ON.Polytope (A j) ∧ ON.Polytope (B j)) ∧
      ∀ t∈Ioo (0:ℝ) 1,
        Tendsto (fun j => error 2 (ON.segment (A j) (B j) t) (A j) (B j) 0 (η j) f)
          atTop (𝓝 0) ∧
        Tendsto (fun j => ON.excess (A j) (B j) (η j) t)
          atTop (𝓝 (factor m t*relaxed X f)) := by
  obtain ⟨hn,hl,A,B,hA,hB,hp,hv⟩ := optimal h hd h₀
  obtain ⟨hm,he⟩ := hv (1/2) (by constructor <;> norm_num)
  exact ⟨hn,hl,A,B,prepare h.body h.center h.unit h.square hd h₀
    (fun j => (hp j).1) (fun j => (hp j).2.1)
    (fun j => (hp j).2.2.2.2.1) (fun j => (hp j).2.2.2.2.2) hA hB hm he,
    fun j => ⟨(hp j).2.2.1,(hp j).2.2.2.1⟩,hv⟩

end Planar.OR
