import ICWFace
import ICWClosed
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

/-- The very same extreme point works for every pair of fitting parameters. -/
theorem extreme_mass (h : Motion K S H d F) (hp : p∈K) :
    ∃ u ∈ K.extremePoints ℝ, ∀ (b : ℝ) (x : Space n),
    (∫ ω in contact K p, max (-(YJ.residual K F b x ω)) 0 ∂σ n) ≤
      ∫ ω in contact K u, max (-(YJ.residual K F b x ω)) 0 ∂σ n := by
  obtain ⟨u,hu,he⟩ := extreme_contact h.body.compact hp
  refine ⟨u,hu,fun b x => ?_⟩
  exact setIntegral_mono_set ((residual_int h b x).neg.pos_part.integrableOn)
    (Eventually.of_forall fun _ => le_max_right _ _)
    (Eventually.of_forall fun _ hx => he hx)

end Planar.ICW
