import JDBase
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JD
open QP
variable {n : ℕ} {ν : Measure (Vec n)}


/-- Differentiate an absolutely continuous law using closed coordinate balls. -/
theorem differentiate [IsProbabilityMeasure ν] (ha : ν ≪ volume) :
    ∃ f : Vec n → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ∀ᵐ x ∂volume, Tendsto (avg ν x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine ⟨fun x => (ν.rnDeriv volume x).toReal,
    (Measure.measurable_rnDeriv ν volume).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · refine (Measure.withDensity_rnDeriv_eq ν volume ha).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top ν volume] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  filter_upwards [Measure.rnDeriv_lt_top ν volume,Besicovitch.ae_tendsto_rnDeriv ν volume]
    with x hx hlim
  simpa only [Function.comp_def,ENNReal.toReal_div,avg,Measure.real] using
    (ENNReal.tendsto_toReal hx.ne).comp hlim

end Planar.JD
