import PLCut

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.PL
open QP
variable {n : ℕ} {a b C : ℝ}

variable {f : Vec (n+1) → ℝ}

theorem Box.avg_meas (hf : Box f) : Measurable (avg f) := by
  have h : StronglyMeasurable (Function.uncurry (slice f)) :=
    (hf.meas.comp (hd n).symm.measurable).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem Box.avg_nonneg (hf : Box f) (x : ℝ) : 0 ≤ avg f x :=
  integral_nonneg (hf.cut x).nn

theorem Box.avg_bounded (hf : Box f) : BddAbove (range (avg f)) := by
  obtain ⟨K,C,hK,_,he⟩ := hf.project
  have hi : IntegrableOn (fun _ : Vec n => C) K := integrableOn_const.mpr (.inr hK.measure_lt_top)
  refine ⟨∫ y, K.indicator (fun _ => C) y,?_⟩
  rintro _ ⟨x,rfl⟩
  exact integral_mono (hf.cut x).int (hi.integrable_indicator hK.measurableSet) (he x)

theorem Box.split_int (hf : Box f) :
    Integrable (Function.uncurry (slice f)) ((volume : Measure ℝ).prod volume) :=
  (((chart_hd n).vol.symm _).integrable_comp hf.int.1).mpr hf.int

theorem Box.avg_int (hf : Box f) : Integrable (avg f) :=
  hf.split_int.integral_prod_left

theorem Box.avg_eq (hf : Box f) : (∫ x, avg f x) = ∫ x, f x := by
  have he := ((chart_hd n).vol.symm _).integral_comp (hd n).symm.measurableEmbedding f
  exact (integral_prod _ hf.split_int).symm.trans he

theorem combine (a b : ℝ) (x y : ℝ) (z w : Vec n) :
    (hd n).symm (a*x+b*y,a • z + b • w) =
      a • (hd n).symm (x,z) + b • (hd n).symm (y,w) := by
  apply (hd n).injective
  rw [(chart_hd n).linear]
  simp only [MeasurableEquiv.apply_symm_apply]
  rfl

end Planar.PL
