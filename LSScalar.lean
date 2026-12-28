import LSBasis
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}

theorem adjust (hn : 0<n) (e : Space n ≃L[ℝ] Space n) :
    ∃ d : ℝ, 0<d ∧ ∃ f : Space n ≃L[ℝ] Space n, (∀ x, f x = d • e x) ∧
      MeasurePreserving f volume volume := by
  have hn : Module.finrank ℝ (Space n) ≠ 0 := by simp [Space,hn.ne']
  let μ := (volume : Measure (Space n)).map e
  let ν := (volume : Measure (Space n))
  letI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let a := Measure.addHaarScalarFactor μ ν
  have ha : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have ha' : 0 < (a:ℝ) := ha
  let d := (a:ℝ)^((Module.finrank ℝ (Space n) : ℝ)⁻¹)
  have hd' : 0 < d := Real.rpow_pos_of_pos ha' _
  have hpow : d ^ Module.finrank ℝ (Space n) = (a:ℝ) := Real.rpow_inv_natCast_pow ha'.le hn
  let u : Space n ≃L[ℝ] Space n := (LinearEquiv.smulOfUnit (M:=Space n) (Units.mk0 d hd'.ne')).toContinuousLinearEquiv
  refine ⟨d,hd',e.trans u,(fun x => rfl),(e.trans u).continuous.measurable,?_⟩
  change Measure.map ((fun y : Space n => d • y) ∘ e) volume = ν
  rw [← Measure.map_map (show Measurable (fun y : Space n => d • y) by fun_prop) e.continuous.measurable]
  have hμ : μ = a • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  change Measure.map (fun y : Space n => d • y) μ = ν
  rw [hμ,ENNReal.smul_def,Measure.map_smul,Measure.map_addHaar_smul ν hd'.ne',
    hpow,abs_of_pos (inv_pos.mpr ha'),smul_smul,
    ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul ha'.le,mul_inv_cancel₀ ha'.ne',
    ENNReal.ofReal_one,one_smul]


end Planar.LS
