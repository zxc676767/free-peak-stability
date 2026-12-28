import JYBase
import HRGamma

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

variable {μ : Measure ℝ} {g : ℝ → ℝ} {A : Set ℝ}

def cap (g : ℝ → ℝ) (u : ℝ) := {t | u < g t}

def weight (μ : Measure ℝ) (g : ℝ → ℝ) (u : ℝ) := μ (cap g u)

def mixing (μ : Measure ℝ) (g : ℝ → ℝ) (a : ℝ) :=
  ENNReal.ofReal a • Measure.dirac 0 +
    (volume.restrict (Ioi (0:ℝ))).withDensity (weight μ g)

/-- Zero denotes the atom. Positive parameters are likelihood levels,
including zero-weight levels which may be assigned any probability. -/
def component (μ : Measure ℝ) (g : ℝ → ℝ) (u : ℝ) :=
  if 0 < u ∧ weight μ g u ≠ 0 then HR.given μ (cap g u) else Measure.dirac 0

theorem cap_meas (hg : Measurable g) (u : ℝ) : MeasurableSet (cap g u) :=
  measurableSet_lt measurable_const hg

theorem cap_anti (g : ℝ → ℝ) : Antitone (cap g) :=
  fun _ _ h _ ht => h.trans_lt ht

theorem weight_meas (μ : Measure ℝ) (g : ℝ → ℝ) : Measurable (weight μ g) :=
  Antitone.measurable fun _ _ h => measure_mono (cap_anti g h)

theorem component_prob [IsFiniteMeasure μ] (g : ℝ → ℝ) (u : ℝ) :
    IsProbabilityMeasure (component μ g u) := by
  rw [component]
  split
  next h =>
    constructor
    erw [HR.given,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel h.2 (measure_ne_top μ _)]
  infer_instance

theorem component_meas (μ : Measure ℝ) (g : ℝ → ℝ) (hA : MeasurableSet A) :
    Measurable (fun u => (component μ g u) A) := by
  have hw := weight_meas μ g
  have h : Measurable (fun u => μ (A ∩ cap g u)) :=
    Antitone.measurable fun _ _ e => measure_mono (inter_subset_inter_right _ (cap_anti g e))
  have he : (fun u => (component μ g u) A) = (fun u =>
      if 0 < u ∧ weight μ g u ≠ 0 then (weight μ g u)⁻¹ * μ (A ∩ cap g u)
      else (Measure.dirac 0) A) := by
    funext u
    simp only [component]
    split
    · rw [HR.given,Measure.smul_apply,Measure.restrict_apply hA]
      rfl
    · rfl
  rw [he]
  exact Measurable.ite (measurableSet_Ioi.inter (hw (measurableSet_singleton 0)).compl)
    (hw.inv.mul h) measurable_const

theorem component_zero (μ : Measure ℝ) (g : ℝ → ℝ) : component μ g 0 = Measure.dirac 0 := by
  simp [component]

theorem weight_component [IsFiniteMeasure μ] (hg : Measurable g) (hu : 0 < u)
    (hA : MeasurableSet A) :
    weight μ g u * component μ g u A = μ.restrict A (cap g u) := by
  rw [Measure.restrict_apply (cap_meas hg _),inter_comm]
  by_cases h : weight μ g u = 0
  · rw [h,zero_mul]
    exact (measure_mono_null inter_subset_right h).symm
  erw [component,if_pos ⟨hu,h⟩,HR.given,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hA,← mul_assoc,ENNReal.mul_inv_cancel h (measure_ne_top μ _),one_mul]

end Planar.JY
