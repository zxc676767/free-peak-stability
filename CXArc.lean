import RefBase
/-! A nondecreasing radius, concave in the transformed time coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Ref
variable {F D : ℝ → ℝ} {n : ℕ} {s c d x y z : ℝ}

structure Arc (s : ℝ) (F : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < F x
  mono : MonotoneOn F (Ioi (0:ℝ))
  ratio : ∀ x y, 0 < x → x < y → T s x * F y ≤ T s y * F x
  chord : ∀ x y z a b : ℝ, 0 < x → 0 < y → 0 < z → 0 ≤ a → 0 ≤ b →
    a+b=1 → a*T s x+b*T s y=T s z → a*F x+b*F y ≤ F z

def Rep (D F : ℝ → ℝ) (s c d : ℝ) (n : ℕ) := ∀ t > d,
  Real.exp t * D t = (c*T s t)^n - (F (t-d))^n

theorem Arc.mul (h : Arc s F) (hc : 0 < c) : Arc s (fun t => c * F t) := by
  refine ⟨fun x hx => mul_pos hc (h.pos x hx),fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (h.mono hx hy hxy) hc.le,?_,?_⟩
  · intro x y hx hxy
    linarith only [mul_le_mul_of_nonneg_left (h.ratio x y hx hxy) hc.le]
  · intro x y z a b hx hy hz ha hb hab e
    linarith only [mul_le_mul_of_nonneg_left (h.chord x y z a b hx hy hz ha hb hab e) hc.le]
end Planar.CX
