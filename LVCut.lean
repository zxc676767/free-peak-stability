import LVBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

variable {D S : Set (Space n)}

/-- Split the selected part S by the cheaper Jacobian; use the first
    map on its complement, whose image is kept as a set. -/
theorem Transport.cut_bound (h : Transport A C X Y)
    (hs : S ⊆ C) (hm : MeasurableSet S) :
    (1:ℝ≥0∞) ≤ volume (X '' (C \ S)) + volume S := by
  let U := S ∩ {x | jac X x ≤ jac Y x}
  have hu : MeasurableSet U := hm.inter
    (measurableSet_le (measurable_jac X) (measurable_jac Y))
  have hv := hm.diff hu
  have h₁ : (C \ S) ∪ U ⊆ C := union_subset diff_subset (inter_subset_left.trans hs)
  have h₂ : C \ ((C \ S) ∪ U) ⊆ S \ U := by
    intro x hx
    exact ⟨by by_contra hx';exact hx.2 (Or.inl ⟨hx.1,hx'⟩),
      fun hu => hx.2 (Or.inr hu)⟩
  have hw := h.cut _ h₁ ((h.c.compact.measurableSet.diff hm).union hu)
  rw [image_union] at hw
  refine hw.trans ((add_le_add (measure_union_le _ _) (measure_mono (image_mono h₂))).trans ?_)
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add (image_le h.lx hu) (image_le h.ly hv)).trans ?_
  have ht : (∫⁻ x in S, ENNReal.ofReal (min (jac X x) (jac Y x))) ≤ volume S := by
    rw [← setLIntegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae h.loss] with x hx
    apply ENNReal.ofReal_le_one.mpr
    unfold deficit at hx
    linarith only [hx.1,sq_nonneg (gap X x)]
  refine le_trans (le_of_eq ?_) ht
  have he : U ∪ (S \ U) = S := Set.union_diff_cancel inter_subset_left
  have hd : Disjoint U (S \ U) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hr := lintegral_union (μ:=volume)
    (f:=fun x => ENNReal.ofReal (min (jac X x) (jac Y x))) hv hd
  rw [he] at hr
  rw [hr]
  congr 1
  · exact setLIntegral_congr_fun hu (Eventually.of_forall fun _ hx =>
      congrArg _ (min_eq_left hx.2).symm)
  exact setLIntegral_congr_fun hv (Eventually.of_forall fun _ hx =>
    congrArg _ (min_eq_right (le_of_not_ge (fun h' => hx.2 ⟨hx.1,h'⟩))).symm)

/-- The resolvent sends Lebesgue measure on the midpoint body to a
    measure dominating the original unit-volume body, with no loss. -/
theorem Transport.push (h : Transport A C X Y) :
    volume.restrict A ≤ (volume.restrict C).map X := by
  refine Measure.le_iff.mpr ?_
  intro D hD
  rw [Measure.restrict_apply hD,Measure.map_apply h.lx.continuous.measurable hD,
    Measure.restrict_apply (h.lx.continuous.measurable hD)]
  let S := X ⁻¹' D ∩ C
  have hs := h.cut_bound (S:=S) inter_subset_right
    ((h.lx.continuous.measurable hD).inter h.c.compact.measurableSet)
  have hu : X '' (C \ S) ⊆ A \ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨h.mem x,fun hx' => hx.2 ⟨hx',hx.1⟩⟩
  have hm : volume A = 1 := by
    rw [← ENNReal.ofReal_toReal h.a.compact.measure_lt_top.ne,
      ← Measure.real,h.unit,ENNReal.ofReal_one]
  have hf : volume (A \ D) ≠ ∞ := measure_ne_top_of_subset diff_subset h.a.compact.measure_lt_top.ne
  apply (ENNReal.add_le_add_iff_left hf).mp
  rw [inter_comm D A,measure_diff_add_inter _ hD,hm]
  exact hs.trans (add_le_add (measure_mono hu) le_rfl)

end Planar.LV

