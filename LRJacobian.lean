import LRNull
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical Pointwise InnerProductSpace
namespace Planar.LR
open Dimension
variable {n : ℕ} {C S : Set (Space n)} {X Y : Space n → Space n}

def jac (X : Space n → Space n) (x : Space n) := |(fderiv ℝ X x).det|

theorem measurable_jac (X : Space n → Space n) : Measurable (jac X) :=
  continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ X))

theorem image_le {L : ℝ≥0} (hx : LipschitzWith L X) (hs : MeasurableSet S) :
    volume (X '' S) ≤ ∫⁻ x in S, ENNReal.ofReal (jac X x) := by
  let D := {x | DifferentiableAt ℝ X x}
  have hd : MeasurableSet D := measurableSet_of_differentiableAt ℝ X
  have hz : volume Dᶜ = 0 := hx.ae_differentiableAt
  have he : X '' S ⊆ X '' (S ∩ D) ∪ X '' Dᶜ := by
    rintro _ ⟨x,hx',rfl⟩
    rcases em (x ∈ D) with h|h
    · exact Or.inl ⟨x,⟨hx',h⟩,rfl⟩
    exact Or.inr ⟨x,h,rfl⟩
  refine ((measure_mono he).trans (measure_union_le _ _)).trans ?_
  rw [image_null hx hz,add_zero]
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume (f':=fderiv ℝ X)
    (hs.inter hd) ?_).trans (lintegral_mono_set inter_subset_left)
  intro x h
  exact (show DifferentiableAt ℝ X x from h.2).hasFDerivAt.hasFDerivWithinAt

/-- Choose the cheaper Jacobian independently at each point. -/
theorem one_le_min {L : ℝ≥0} (hC : MeasurableSet C)
    (hx : LipschitzWith L X) (hy : LipschitzWith L Y)
    (hh : ∀ S ⊆ C, MeasurableSet S →
      (1:ℝ≥0∞) ≤ volume (X '' S) + volume (Y '' (C \ S))) :
    (1:ℝ≥0∞) ≤ ∫⁻ x in C, ENNReal.ofReal (min (jac X x) (jac Y x)) := by
  let S := C ∩ {x | jac X x ≤ jac Y x}
  have hs : MeasurableSet S := hC.inter (measurableSet_le (measurable_jac X) (measurable_jac Y))
  have ht := hC.diff hs
  have he : S ∪ (C \ S) = C := by
    have : S ⊆ C := inter_subset_left
    exact Set.union_diff_cancel this
  have hd : Disjoint S (C \ S) := Set.disjoint_left.mpr (fun x h h' => h'.2 h)
  refine ((hh S inter_subset_left hs).trans
    (add_le_add (image_le hx hs) (image_le hy ht))).trans_eq ?_
  have hr := lintegral_union (μ:=volume)
    (f:=fun x => ENNReal.ofReal (min (jac X x) (jac Y x))) ht hd
  rw [he] at hr
  rw [hr]
  congr 1
  · apply setLIntegral_congr_fun hs
    exact Eventually.of_forall (fun x h => congrArg _ (min_eq_left h.2).symm)
  apply setLIntegral_congr_fun ht
  apply Eventually.of_forall
  intro x h
  have h' : jac Y x ≤ jac X x := le_of_not_ge (fun h' => h.2 ⟨h.1,h'⟩)
  rw [min_eq_right h']

end Planar.LR
