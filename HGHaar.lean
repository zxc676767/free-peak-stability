import HGBase
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

open scoped NNReal
open MeasureTheory.Measure Module

theorem volume_preimage {R : ℝ≥0} {f : Space n → Space n} (hf : AntilipschitzWith R f)
    (hU : U ⊆ f ⁻¹' V) :
    volume U ≤ (R:ℝ≥0∞)^n * volume V := by
  let μ := (μH[finrank ℝ (Space n)] : Measure (Space n))
  have hm := (measure_mono (μ:=μ) hU).trans (hf.hausdorffMeasure_preimage_le (by positivity) V)
  rw [ENNReal.rpow_natCast] at hm
  change μ U ≤ (R : ℝ≥0∞) ^ finrank ℝ (Space n) * μ V at hm
  rw [show finrank ℝ (Space n) = n from finrank_euclideanSpace_fin] at hm
  have hv := isAddLeftInvariant_eq_smul (volume : Measure (Space n)) μ
  rw [hv,Measure.smul_apply,Measure.smul_apply,ENNReal.smul_def,ENNReal.smul_def,
    smul_eq_mul,smul_eq_mul,mul_left_comm ((R:ℝ≥0∞)^n)]
  exact mul_le_mul_left' hm _

theorem volume_real_preimage {R : ℝ≥0} {f : Space n → Space n} (hf : AntilipschitzWith R f)
    (hU : U ⊆ f ⁻¹' V) (hV : volume V ≠ ∞) :
    volume.real U ≤ (R:ℝ)^n * volume.real V := by
  have hp : (R:ℝ≥0∞)^n * volume V ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hV.lt_top).ne
  have h := ENNReal.toReal_mono hp (volume_preimage hf hU)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow] at h
  exact h

end Planar.HG
