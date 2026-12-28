import BPBase
import Mathlib.Analysis.Convex.Continuous

/-! Common hypotheses for the constrained moment theorem.  We work on the
open interval, so that values off the interval are immaterial. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

structure Dom (I : Set ℝ) : Prop where
  nonempty : I.Nonempty
  pos : ∀ x ∈ I, 0 < x
  lower : ∀ {x y}, y ∈ I → 0 < x → x ≤ y → x ∈ I
  isOpen : IsOpen I

structure Adm (I : Set ℝ) (R : ℝ → ℝ) : Prop where
  nn : ∀ x ∈ I, 0 ≤ R x
  mono : MonotoneOn R I
  conc : ConcaveOn ℝ I R

def Zeros (I : Set ℝ) (g : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ A : Finset ℝ, (∀ t ∈ A, t ∈ I ∧ g t = 0) → A.card ≤ k

def combo (η : ℕ → ℝ → ℝ) {k : ℕ} (c : Fin (k+1) → ℝ) (t : ℝ) :=
  ∑ i, c i * η i.val t

structure System (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ) : Prop where
  dom : Dom I
  dim : 0 < n
  wc : ContinuousOn w I
  wp : ∀ x ∈ I, 0 < w x
  unit : ∀ x ∈ I, η 0 x = 1
  cont : ∀ i ≤ k, ContinuousOn (η i) I
  int : ∀ i ≤ k, IntegrableOn (fun t => (1+t)^n * |η i t| * w t) I
  cheb : ∀ j ≤ k, ∀ c : Fin (j+1) → ℝ, c ≠ 0 → Zeros I (combo η c) j

def mom (I : Set ℝ) (n : ℕ) (w e R : ℝ → ℝ) :=
  ∫ t in I, e t * R t ^ n * w t

def Spline (I : Set ℝ) (S : ℝ → ℝ) (j : ℕ) (b : Bool) : Prop :=
  ∃ (α β : ℝ) (A : Finset ℝ) (u : ℝ → ℝ), 0 ≤ α ∧ 0 ≤ β ∧
    (∀ a ∈ A, a ∈ I ∧ 0 < u a) ∧
    (∀ t ∈ I, S t = α + β*t + ∑ a ∈ A, u a * min t a) ∧
    j = 2*A.card + (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) ∧
    (b = true ↔ 0 < β) ∧ 0 < j

end Planar.MT
