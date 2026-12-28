import ZTResult
import ZTMotion
import ZTOdd

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension NP NJ OQ OR
variable {m : ℕ} {Y : Set (Space (m+2))}
  {d : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- The two hypotheses on the trace in the matching theorem are automatic
    for an odd trace on a centrally symmetric limiting body. -/
theorem symmetry (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hY : ∀ y∈Y, -y∈Y) (hF : ∀ᵐ ω ∂σ (m+2), F (-ω) = -F ω) :
    (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0 ∧ ∃ x, QC.best Y F=QC.cost Y F 0 x :=
  ⟨odd_mean hY hF,odd_best (recovery_motion hk hz hf hr hd hd') hY hF⟩

end Planar.ZT
