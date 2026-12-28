import LVCut

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

variable {φ : Space n → ℝ} {M : ℝ}

theorem Transport.lower (h : Transport A C X Y) (hf : Continuous φ)
    (hp : ∀ x ∈ A, 0 ≤ φ x) :
    (∫ x in A, φ x) ≤ ∫ x in C, φ (X x) := by
  have hi := (hf.comp h.lx.continuous).continuousOn.integrableOn_compact
    (μ:=volume) h.c.compact
  have hu : Integrable φ ((volume.restrict C).map X) :=
    (integrable_map_measure hf.aestronglyMeasurable h.lx.continuous.measurable.aemeasurable).mpr hi
  rw [← integral_map h.lx.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_mono_measure h.push ?_ hu
  exact (ae_map_iff h.lx.continuous.measurable.aemeasurable
    (measurableSet_le measurable_const hf.measurable)).mpr
    (Eventually.of_forall fun x => hp _ (h.mem x))

theorem Transport.pair (h : Transport A C X Y) (hf : Continuous φ)
    (hp : ∀ x ∈ A, |φ x| ≤ M) :
    |(∫ x in C, φ (X x)) - ∫ x in A, φ x| ≤ M*(volume.real C-1) := by
  have h₁ := h.lower (φ:=fun x => M+φ x) (continuous_const.add hf) (fun x hx =>
    by dsimp only;linarith only [(abs_le.mp (hp _ hx)).1])
  have h₂ := h.lower (φ:=fun x => M-φ x) (continuous_const.sub hf) (fun x hx =>
    sub_nonneg.mpr (abs_le.mp (hp _ hx)).2)
  have hi := hf.continuousOn.integrableOn_compact (μ:=volume) h.a.compact
  have hj : IntegrableOn (fun x => φ (X x)) C :=
    (hf.comp h.lx.continuous).continuousOn.integrableOn_compact h.c.compact
  have ha : IntegrableOn (fun _ => M) A := integrableOn_const.mpr (Or.inr h.a.compact.measure_lt_top)
  have hc : IntegrableOn (fun _ => M) C := integrableOn_const.mpr (Or.inr h.c.compact.measure_lt_top)
  rw [integral_add ha hi,integral_add hc hj,setIntegral_const,setIntegral_const,h.unit] at h₁
  rw [integral_sub ha hi,integral_sub hc hj,setIntegral_const,setIntegral_const,h.unit] at h₂
  simp only [smul_eq_mul,one_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Planar.LV

