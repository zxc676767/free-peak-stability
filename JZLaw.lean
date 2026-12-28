import QPMarginal
import QBase
import NDCompact
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JZ
open QP Dimension
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ}


/-- Forget the Euclidean norm, preserving coordinates and Lebesgue measure. -/
abbrev coords (n : ℕ) : Space n ≃ᵐ Vec n := EuclideanSpace.measurableEquiv (Fin n)

def euclidean (p : Vec n → ℝ) (x : Space n) := p (coords n x)

theorem coord_cont (n : ℕ) : Continuous (coords n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).continuous

theorem sampling_mp (h : QP.Density ν p) :
    MeasurePreserving (coords n) (sampling (euclidean p)) ν := by
  have hvol := EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  have hm := (coords n).measurable
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA,h.law,sampling,withDensity_apply _ hA,
    withDensity_apply _ (hm hA),← lintegral_indicator hA,← lintegral_indicator (hm hA)]
  erw [← hvol.lintegral_comp (h.meas.ennreal_ofReal.indicator hA)]
  apply lintegral_congr
  intro x
  rfl

theorem log_concave (h : QP.Density ν p) :
    ConcaveOn ℝ (positive (euclidean p)) (fun x => Real.log (euclidean p x)) := by
  refine ⟨?_,?_⟩
  · intro x hx y hy a b ha hb he
    exact h.shape.1 (show coords n x ∈ _ from hx) (show coords n y ∈ _ from hy) ha hb he
  intro x hx y hy a b ha hb he
  exact h.shape.2 (show coords n x ∈ _ from hx) (show coords n y ∈ _ from hy) ha hb he

variable [IsProbabilityMeasure ν]

theorem mass (h : QP.Density ν p) :
    Integrable (euclidean p) ∧ (∫ x, euclidean p x) = 1 := by
  have he : ∫⁻ x, ENNReal.ofReal (euclidean p x) = 1 := by
    have hh := congrArg (fun μ : Measure (Vec n) => μ univ) (sampling_mp h).map_eq
    simpa only [Measure.map_apply (coords n).measurable MeasurableSet.univ,
      preimage_univ,sampling,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      measure_univ] using hh
  have hp : 0 ≤ᵐ[volume] euclidean p := Eventually.of_forall fun _ => h.nn _
  have hi : Integrable (euclidean p) :=
    ⟨(h.meas.comp (coords n).measurable).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hp,he];simp⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  refine ⟨hi,?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)] using congrArg ENNReal.toReal he

theorem law (h : QP.Density ν p) (hc : UpperSemicontinuous p) :
    ND.Law 0 (euclidean p) := by
  obtain ⟨hi,hh⟩ := mass h
  exact ⟨fun _ => h.nn _,hi,hh,hc.comp_continuous (coord_cont _),
    fun h => (lt_irrefl _ h).elim,fun _ => log_concave h,fun h => (lt_irrefl _ h).elim⟩

end Planar.JZ
