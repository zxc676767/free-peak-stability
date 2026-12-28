import LKDist

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t C D ε : ℝ}
  {A B : Set (Space (n+1))} {f : Space (n+1) → ℝ}

/-- The coordinate direction is free, but must be shared by both levels.
It can vary with the density. Translation of the projected base is allowed. -/
def Projected (s : ℝ) (f : Space (n+1) → ℝ) := AtRoots s (InChart Parallel) f

theorem Projected.of_common (h : JS.Roots (n+1) s u v) (e : Chart n)
    (he : MeasurePreserving e volume volume)
    (hp : LI.base (e ⁻¹' unitLevel f u) = LI.base (e ⁻¹' unitLevel f v)) :
    Projected s f := ⟨u,v,h,e,he,Parallel.of_eq hp⟩

theorem global_dist (hs : 0<1+((n+1:ℕ):ℝ)*s) (hq : Beam n) :
    ∃ C > 0, ∀ f : Space (n+1) → ℝ, Law s f → Projected s f →
      FP.dist s f ≤ C*Real.sqrt (V.errorV s f) :=
  hq.quantitative.global_dist (Nat.succ_pos _) hs (by positivity)

theorem global_modulus (hs : 0<1+((n+1:ℕ):ℝ)*s) (hq : Beam n) :
    ∃ C > 0, ∀ ε ≥ 0, modulusOn (n+1) s (InChart Parallel) ε ≤ C*Real.sqrt ε :=
  hq.quantitative.global_modulus (Nat.succ_pos _) hs (by positivity)

theorem unrestricted_dist (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hd : 0<D) (h : Overlap n (fun _ _ => True) D) :
    ∃ C > 0, ∀ f : Space (n+1) → ℝ, Law s f →
      FP.dist s f ≤ C*Real.sqrt (V.errorV s f) :=
  JS.global_dist (Nat.succ_pos _) hs (h.unrestricted hd)

theorem unrestricted_modulus (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hd : 0<D) (h : Overlap n (fun _ _ => True) D) :
    ∃ C > 0, ∀ ε ≥ 0, FP.modulus (n+1) s ε ≤ C*Real.sqrt ε :=
  JS.global_modulus (Nat.succ_pos _) hs (h.unrestricted hd)

end Planar.LK
