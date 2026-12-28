import QPBase
import QLCube

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem uniform (k : ℕ) : Spec (raw k) (QL.unif k) (fun _ => 0) 0 0 := by
  have hu : MeasurePreserving (QL.unif k) (raw k) (Center.cube k) :=
    ⟨(QL.unif_cont _).measurable,QL.unif_map _⟩
  let S := QL.box k 1
  have hs : MeasurableSet S := QL.box_meas _ _
  let p := S.indicator (fun _ => (1:ℝ))
  have h (x : Vec k) : 0 < p x ↔ x ∈ S := by by_cases hx : x ∈ S <;> simp [p,hx]
  refine ⟨hu.measurable,⟨measurable_const,integrable_zero _ _ _,by simp,by simp,
    by simp,by simp,by simp⟩,p,0,measurable_const.indicator hs,
    fun x => indicator_nonneg (fun _ _ => zero_le_one) x,?_,?_,?_⟩
  · have hc : Convex ℝ S := by
      intro x hx y hy i j hi hj hij l
      exact (convex_Icc (0:ℝ) 1) (hx l) (hy l) hi hj hij
    simp only [h,setOf_mem_eq]
    refine ⟨hc,?_⟩
    intro x hx y hy i j hi hj hij
    simp [p,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem (hc hx hy hi hj hij)]
  · rw [hu.map_eq,QL.cube_box,← withDensity_indicator_one hs]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [p,hx]
  · have hS : ∀ᵐ x ∂Center.cube k, x ∈ S := by
      rw [QL.cube_box]
      exact ae_restrict_mem hs
    filter_upwards [hu.quasiMeasurePreserving.ae hS] with x hx
    simp [p,indicator_of_mem hx]

def sumE (k : ℕ) (x : Vec k) := (∑ i, x i) - k

theorem sumE_law (k : ℕ) : MeasurePreserving (sumE k) (raw k)
    ((Center.cube k).map (fun z => Center.W k 0 z - (k:ℝ))) := by
  have h : sumE k = (fun z => Center.W k 0 z - (k:ℝ)) ∘ QL.unif k := by
    ext x
    simp [QL.unif,Center.W,Center.rate,sumE]
  rw [h]
  exact (show MeasurePreserving (fun z => Center.W k 0 z - (k:ℝ)) (Center.cube k)
    _ from ⟨(Center.W_measurable _ _).sub measurable_const,rfl⟩).comp
    ⟨(QL.unif_cont _).measurable,QL.unif_map _⟩

end Planar.QP
