import LDTrialL1
noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LY
open KY LD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "S" => sphere (0:E) 1
local notation "D" => E →L[ℝ] ℝ

def wulff (K : Set E) (R δ : ℝ) (b : (E →L[ℝ] ℝ) → E → ℝ) : Set E :=
  {x | ‖x‖ ≤ R ∧ ∀ p∈bodyPolar K, p x ≤ 1+δ*b p x}

structure Perturb (G H : LD.Profile μ) (A δ : ℝ) (b : (E →L[ℝ] ℝ) → E → ℝ) : Prop where
  cap : ∀ y∈H.body, ∀ p∈bodyPolar G.body, p y ≤ 1+δ*b p y
  active : ∀ y∈H.body, y∉interior H.body →
    ∃ q∈bodyPolar G.body, q y = 1+δ*b q y
  bound : ∀ y∈H.body, ∀ p∈bodyPolar G.body, |b p y| ≤ A

end Planar.LY
