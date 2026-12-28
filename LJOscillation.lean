import LJIntegrated
import KANumbers
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}

def mean (S : Base n) (H : Space n → ℝ) := ∫ x, H x ∂μ S

theorem normalized (S : Base n) (F : Space n → ℝ) :
    volume.real S.carrier * (∫ x, F x ∂μ S) = ∫ x in S.carrier, F x := by
  rw [μ,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← mul_assoc]
  rw [show (volume S.carrier).toReal = volume.real S.carrier from rfl,
      mul_inv_cancel₀ S.pos.ne',one_mul]

theorem uniform_int (h : IntegrableOn F S.carrier) : Integrable F (μ S) :=
  h.integrable.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp S.pos).1.ne')

theorem Control.unnormalized (h : Control S H D W (1/2))
    (hh : IntegrableOn H S.carrier) (hd : IntegrableOn D S.carrier) (hw : IntegrableOn W S.carrier)
    (hn : ∀ x ∈ S.carrier, 0 ≤ W x) (m : ℕ) :
    1/4*(∫ x in S.carrier, |H x - mean S H|) ≤
      8*2^n/((m:ℝ)+2)*(∫ x in S.carrier, W x) +
      2*2^n*((m:ℝ)+2)*(∫ x in S.carrier, D x) := by
  have hi := mul_le_mul_of_nonneg_left
    (h.integrated (uniform_int hh) (uniform_int hd) (uniform_int hw) hn m) S.pos.le
  unfold dev at hi
  rw [← normalized S,← normalized S W,← normalized S D]
  unfold mean
  linarith only [hi]

theorem Control.oscillation {δ : ℝ} (h : Control S H D W (1/2))
    (hh : IntegrableOn H S.carrier) (hd : IntegrableOn D S.carrier) (hw : IntegrableOn W S.carrier)
    (hn : ∀ x ∈ S.carrier, 0 ≤ W x) (hδ : 0 < δ) (hs : δ ≤ 1/16)
    (hv : (∫ x in S.carrier, W x) ≤ 5) (hm : (∫ x in S.carrier, D x) ≤ 8*δ) :
    (∫ x in S.carrier, |H x - mean S H|) ≤ 800*2^n * Real.sqrt δ := by
  obtain ⟨m,he⟩ := KA.select_mesh hδ hs
  have h0 := h.unnormalized hh hd hw hn m
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 8*2^n/((m:ℝ)+2) by positivity))
    (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2*2^n*((m:ℝ)+2) by positivity))
  have h2 := h0.trans h1
  rw [show 8*2^n/((m:ℝ)+2)*5+2*2^n*((m:ℝ)+2)*(8*δ) =
    2^n*(8/((m:ℝ)+2)*5+4*((m:ℝ)+2)*(4*δ)) by ring] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^n by positivity))
  linarith only [h3]

end Planar.LJ
