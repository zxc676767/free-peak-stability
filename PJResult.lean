import PJArc
import PJFace
import PJLaw

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

attribute [local instance] LB.unit_prob

/-- The total mass of a single normal is twice the area of its cone. -/
theorem total (hp : p ∈ bodyPolar G.body) :
    (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) =
      2 * volume.real (NI.cone (facet G p)) := by
  have h := normal_integral hp (φ:=fun _ => (1:ℝ)) measurable_const
  simp only [mul_one,integral_const,smul_eq_mul] at h
  rw [h,law_closed hp isClosed_univ,inter_univ]

/-- The weighted radial law on a supporting face is its total mass times the
pushforward of the uniform distribution under an affine parameterization.
A singleton face has zero cone area, and no division by its mass is used. -/
theorem law_eq (hp : p ∈ bodyPolar G.body) (h : facet G p = segment ℝ a b) :
    law G p = (law G p univ) • (LB.unit.map (arc a b)) := by
  have hclosed (S : Set (Space 2)) (hs : IsClosed S) :
      law G p S = ((law G p univ) • (LB.unit.map (arc a b))) S := by
    rw [Measure.smul_apply,smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    change (law G p).real S = (law G p).real univ * (LB.unit.map (arc a b)).real S
    rw [law_closed hp hs,law_closed hp isClosed_univ,inter_univ,cone_closed h hs,mul_assoc]
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed hclosed (hclosed _ isClosed_univ)
  rw [BorelSpace.measurable_eq (α:=Space 2),borel_eq_generateFrom_isClosed]

theorem integral_eq (hp : p ∈ bodyPolar G.body) (h : facet G p = segment ℝ a b)
    {φ : Space 2 → ℝ} (hf : Measurable φ) :
    (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2*φ (location G ω) else 0 ∂σ 2) =
      (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) *
        (∫ t, φ (arc a b t) ∂LB.unit) := by
  rw [normal_integral hp hf,law_eq hp h,integral_smul_measure,
    integral_map (arc_cont a b).measurable.aemeasurable hf.aestronglyMeasurable,
    smul_eq_mul,total hp]
  change (law G p).real univ * _ = _
  rw [law_closed hp isClosed_univ,inter_univ]

theorem uniform (hp : p ∈ bodyPolar G.body) (hx : x ∈ G.body) (hpx : p x = 1) :
    ∃ a b, facet G p = segment ℝ a b ∧ ∀ φ : Space 2 → ℝ, Measurable φ →
      (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2*φ (location G ω) else 0 ∂σ 2) =
        (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) *
          (∫ t, φ (arc a b t) ∂LB.unit) := by
  obtain ⟨a,b,h⟩ := facet_segment hx hpx
  exact ⟨a,b,h,fun _ hf => integral_eq hp h hf⟩

end Planar.PJ
