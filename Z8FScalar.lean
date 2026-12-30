import Z8GJoin
import Z8DNormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8F

structure Scalar (p q C y : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hpq : p+q=1
  hC : 0 < C
  sides : ∃ a b : ℝ, a ∈ Ioc 0 (p^2) ∧ b ∈ Ioc 0 (q^2) ∧ q*(-Real.log q-p) ≤ a ∧
    C*y = a-b ∧ C^2 ≤ Z8D.spread p q a b ∧ Z8D.lowerSpread p q a b (b/q^2) ≤ C^2

def Check : Prop := ∀ {p q C y k : ℝ}, Scalar p q C y → k ∈ Icc 0 (5/6) →
  p+C*k/Z8D.stretch k ≤ 1 → p+C*k/Z8D.stretch k - QC.Phi (k+y*Z8D.stretch k) ≤ Z8D.bound k

end Planar.Z8F