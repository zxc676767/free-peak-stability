import JBConcave
import JMThreshold

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JB
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}
open JD Metric
variable {P : Measure SeqR} {T : SeqR →L[ℝ] Vec n} {a b r : ℝ}

variable {q : Family}

def HasDensity (ν : Measure (Vec n)) : Prop :=
  ∃ p : Vec n → ℝ, UpperSemicontinuous p ∧ (∀ x, 0 ≤ p x) ∧
    ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)) ∧
    Integrable p ∧ (∫ x, p x) = 1 ∧
    ν = volume.withDensity (fun x => ENNReal.ofReal (p x))

theorem image (g : Series P q) (ha : P.map T ≪ volume) : HasDensity (P.map T) := by
  letI := g.prob
  letI : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map T.continuous.measurable.aemeasurable
  obtain ⟨p,hc,hn,hs,he⟩ := projected g.lc ha
  have hh := congrArg (fun μ : Measure (Vec n) => μ univ) he.symm
  have hm : (∫⁻ x, ENNReal.ofReal (p x)) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] using hh
  have hp : 0 ≤ᵐ[volume] p := Eventually.of_forall hn
  have hi : Integrable p :=
    ⟨hc.measurable.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal hp,hm];simp⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hm
  refine ⟨p,hc,hn,hs,hi,?_,he⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg hn)] using congrArg ENNReal.toReal hm

theorem linear_projection (g : Series P q) (T : SeqR →L[ℝ] Vec n)
    (hT : Function.Surjective T) : HasDensity (P.map T) :=
  image g (g.linear_ac _ T hT)

theorem coordinate_projection (g : Series P q) (ι : Fin n ↪ ℕ) :
    HasDensity (P.map (fun x i => x (ι i))) := by
  let L : SeqR →L[ℝ] Vec n :=
    { toFun := fun x i => x (ι i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := continuous_pi fun i => continuous_apply (ι i) }
  exact image (T:=L) g (g.projections _ ι)

end Planar.JB
