import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import FullMoment
import RealLineDensity
import Counterexample

/-! Volume-preserving linear changes of coordinates. This allows a single
Euclidean definition of failure in every dimension. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Planar.Dimension
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace E] [MeasureSpace F]
    [BorelSpace E] [BorelSpace F]

theorem coordinates [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hn : Module.finrank ℝ F ≠ 0) :
    ∃ e : E ≃L[ℝ] F, MeasurePreserving e volume volume := by
  letI := FiniteDimensional.proper_real F
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let μ := (volume : Measure E).map e
  let ν := (volume : Measure F)
  letI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let a := Measure.addHaarScalarFactor μ ν
  have ha : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have ha' : 0 < (a:ℝ) := ha
  let d := (a:ℝ)^((Module.finrank ℝ F : ℝ)⁻¹)
  have hd' : 0 < d := Real.rpow_pos_of_pos ha' _
  have hpow : d ^ Module.finrank ℝ F = (a:ℝ) := Real.rpow_inv_natCast_pow ha'.le hn
  let u : F ≃L[ℝ] F := (LinearEquiv.smulOfUnit (M:=F) (Units.mk0 d hd'.ne')).toContinuousLinearEquiv
  refine ⟨e.trans u,(e.trans u).continuous.measurable,?_⟩
  change Measure.map ((fun y : F => d • y) ∘ e) volume = ν
  rw [← Measure.map_map (show Measurable (fun y : F => d • y) by fun_prop) e.continuous.measurable]
  have hμ : μ = a • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  change Measure.map (fun y : F => d • y) μ = ν
  rw [hμ,ENNReal.smul_def,Measure.map_smul,Measure.map_addHaar_smul ν hd'.ne',
    hpow,abs_of_pos (inv_pos.mpr ha'),smul_smul,
    ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul ha'.le,mul_inv_cancel₀ ha'.ne',
    ENNReal.ofReal_one,one_smul]

structure Density (s : ℝ) (f : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : (∫ x, f x) = 1
  usc : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => (f x)^s)

def L (n : ℕ) (s : ℝ) (f : E → ℝ) (α : ℝ) :=
  (∏ j ∈ Finset.Icc 1 n, (1-α+(j:ℝ)*s)) *
    (∫ x in {x | 0 < f x}, (f x)^(1-α))

variable {s : ℝ} {f : F → ℝ}

theorem Density.pull (hf : Density s f) (e : E ≃L[ℝ] F)
    (he : MeasurePreserving e volume volume) : Density s (f ∘ e) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨fun _ => hf.nonneg _, (he.integrable_comp_emb hm).mpr hf.integrable,
    (he.integral_comp hm f).trans hf.mass, ?_, ?_⟩
  · rw [upperSemicontinuous_iff_isOpen_preimage]
    exact fun y => (upperSemicontinuous_iff_isOpen_preimage.mp hf.usc y).preimage e.continuous
  · refine ⟨?_,?_⟩
    · intro x hx y hy a b ha hb hab
      change 0 < f (e (a • x + b • y))
      rw [map_add,map_smul,map_smul]
      exact hf.concave.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      simp only [Function.comp_apply,map_add,map_smul]
      exact hf.concave.2 hx hy ha hb hab

theorem Density.L_pull (hf : Density s f) (e : E ≃L[ℝ] F)
    (he : MeasurePreserving e volume volume) (n : ℕ) :
    L n s (f ∘ e) = L n s f := by
  ext α
  unfold L
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf.usc.measurable
  have h' : MeasurableSet {x | 0 < (f ∘ e) x} := h.preimage he.measurable
  rw [← integral_indicator h,← integral_indicator h']
  congr 1
  rw [← he.integral_comp hm]
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,Function.comp]

end Planar.Dimension
