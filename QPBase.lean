import QLNoiseBase
import QBBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


structure Moments (μ : Measure X) (U : X → ℝ) (v a : ℝ) : Prop where
  meas : Measurable U
  one : Integrable U μ
  two : Integrable (fun x => U x ^ 2) μ
  three : Integrable (fun x => U x ^ 3) μ
  mean : (∫ x, U x ∂μ) = 0
  variance : (∫ x, U x ^ 2 ∂μ) = v
  third : (∫ x, U x ^ 3 ∂μ) = a

structure Spec (μ : Measure X) (F : X → X) (U : X → ℝ) (v a : ℝ) : Prop where
  meas : Measurable F
  moments : Moments μ U v a
  law : ∃ (p : X → ℝ) (c : ℝ), Measurable p ∧ (∀ x, 0 ≤ p x) ∧
    ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)) ∧
    μ.map F = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
    ∀ᵐ x ∂μ, 0 < p (F x) ∧ -Real.log (p (F x)) = U x + c

omit [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

theorem Moments.pull {f : Y → X} (h : Moments μ U v a) (hf : MeasurePreserving f ν μ) :
    Moments ν (U ∘ f) v a := by
  refine ⟨h.meas.comp hf.measurable,(hf.integrable_comp h.one.1).mpr h.one,
    (hf.integrable_comp h.two.1).mpr h.two,(hf.integrable_comp h.three.1).mpr h.three,
    ?_,?_,?_⟩
  · rw [← h.mean,← hf.map_eq,integral_map hf.measurable.aemeasurable
      h.meas.aestronglyMeasurable];rfl
  · rw [← h.variance,← hf.map_eq,integral_map hf.measurable.aemeasurable
      (h.meas.pow_const 2).aestronglyMeasurable];rfl
  · rw [← h.third,← hf.map_eq,integral_map hf.measurable.aemeasurable
      (h.meas.pow_const 3).aestronglyMeasurable];rfl

theorem mp_fst (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ := ⟨measurable_fst,by simp⟩

theorem mp_snd (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν := ⟨measurable_snd,by simp⟩

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev raw (n : ℕ) : Measure (Vec n) := Measure.pi fun _ => CX.noise

end Planar.QP
