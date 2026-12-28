import ZTSymmetry
import ORDerivative

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension NP NJ OQ OR
variable {m : ℕ} {Y : Set (Space (m+2))}
  {d : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem aligned_mean {A B C : ℕ → Set (Space (m+2))}
    (h : OP.Aligned Y A B C d F) :
    (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0 := by
  have he := OR.drift_zero h
  unfold OR.drift OR.average at he
  have hn : 0<((m+2:ℕ):ℝ) := by positivity
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp
    ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_right
      (sq_pos_of_pos hn).ne')).resolve_left (half_pos hn).ne'

end Planar.ZT
