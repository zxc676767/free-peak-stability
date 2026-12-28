import LDProb
import FGQuantileStrict

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s t c d u r : ℝ}

variable {Ω : Type*}
    {A : Set Ω} {f : Ω → ℝ} {U : Ω → ℝ} {B : ℝ → Set Ω}
    {F : ℝ → ℝ}

def tilt (A : Set Ω) (c : ℝ) (x : Ω) :=
  2*A.indicator (fun _ => (1:ℝ)) x - (1+c)

theorem tilt_on {x : Ω} (hx : x ∈ A) : tilt A c x = 1-c := by
  rw [tilt,indicator_of_mem hx]
  ring

theorem tilt_off {x : Ω} (hx : x ∉ A) : tilt A c x = -1-c := by
  rw [tilt,indicator_of_not_mem hx]
  ring

theorem tilt_le (A : Set Ω) (x : Ω) (c v : ℝ) :
    tilt A c x * v ≤ charge c v := by
  by_cases h : x ∈ A
  · rw [tilt_on h,charge]
    linarith only [le_abs_self v]
  rw [tilt_off h,charge]
  linarith only [neg_le_abs v]

theorem tilt_mul (A : Set Ω) (c : ℝ) (f : Ω → ℝ) :
    (fun x => tilt A c x * f x) =
    (fun x => 2 * A.indicator f x - (1+c)*f x) := by
  ext x
  by_cases h : x ∈ A <;> simp [tilt,h] <;> ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem tilt_mul_int (hA : MeasurableSet A) (c : ℝ) (hf : Integrable f μ) :
    Integrable (fun x => tilt A c x * f x) μ := by
  rw [tilt_mul]
  exact ((hf.indicator hA).const_mul _).sub (hf.const_mul _)

theorem tilt_pairing (hA : MeasurableSet A) (c : ℝ) (hf : Integrable f μ) :
    (∫ x, tilt A c x * f x ∂μ) =
      2 * (∫ x in A, f x ∂μ) - (1+c)*(∫ x, f x ∂μ) := by
  rw [tilt_mul, integral_sub ((hf.indicator hA).const_mul _) (hf.const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hA]

variable [IsProbabilityMeasure μ]

theorem tilt_int (hA : MeasurableSet A) (c : ℝ) :
    Integrable (tilt A c) μ := by
  simpa using tilt_mul_int hA c (integrable_const (μ:=μ) (1:ℝ))

theorem tilt_price (h : FG.QuantileData μ U B F) (hc : c ∈ Icc (-1:ℝ) 1) :
    (∫ x, tilt (B c) c x ∂μ) = F c := by
  have ht := tilt_pairing (h.meas _ hc) c (integrable_const (μ:=μ) (1:ℝ))
  simp [Measure.real] at ht
  rw [h.formula _ hc,Measure.real]
  linarith only [ht]

omit [IsProbabilityMeasure μ] in
theorem tilt_zero (h : FG.QuantileData μ U B F) (hc : c ∈ Icc (-1:ℝ) 1) :
    (∫ x, tilt (B c) c x * U x ∂μ) = 0 := by
  have hm := h.bias 1 (by norm_num)
  rw [h.upper,setIntegral_univ] at hm
  rw [tilt_pairing (h.meas _ hc) c h.int,h.bias _ hc,hm]
  ring

theorem tilt_affine (h : FG.QuantileData μ U B F) (hc : c ∈ Icc (-1:ℝ) 1)
    (d l : ℝ) : (∫ x, tilt (B c) c x * (d-l*U x) ∂μ) = F c * d := by
  have he (x : Ω) : tilt (B c) c x * (d-l*U x) =
      tilt (B c) c x*d - l*(tilt (B c) c x * U x) := by ring
  simp_rw [he]
  rw [integral_sub ((tilt_int (μ:=μ) (h.meas _ hc) c).mul_const d)
      ((tilt_mul_int (h.meas _ hc) c h.int).const_mul l),
    integral_mul_const,integral_const_mul,tilt_zero h hc,tilt_price h hc,mul_zero,sub_zero]

theorem affine_price (h : FG.QuantileData μ U B F) (hc : c ∈ Icc (-1:ℝ) 1)
    (d l : ℝ) : F c * d ≤ ∫ x, charge c (d-l*U x) ∂μ := by
  have hi := (integrable_const (μ:=μ) d).sub (h.int.const_mul l)
  rw [← tilt_affine h hc d l]
  exact integral_mono (tilt_mul_int (h.meas _ hc) c hi) (charge_int c hi)
    (fun x => tilt_le _ x _ _)

end Planar.LB

