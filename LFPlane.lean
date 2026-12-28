import LBBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def point (q y : ℝ) : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q,y]

@[simp] theorem fst (q y : ℝ) : point q y 0 = q := rfl
@[simp] theorem snd (q y : ℝ) : point q y 1 = y := rfl

theorem point_smul (q y r : ℝ) : r • point q y = point (r*q) (r*y) := by
  ext j
  fin_cases j <;> rfl

@[fun_prop] theorem point_cont {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => point (f x) (g x)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (f:=fun x => ![f x,g x]) ?_
  apply continuous_pi
  intro j
  fin_cases j
  · exact hf
  exact hg

def splitE : E ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

theorem split_mp : MeasurePreserving splitE :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

theorem split_inv (q y : ℝ) : splitE.symm (q,y) = point q y := by
  apply splitE.injective
  rw [MeasurableEquiv.apply_symm_apply]; rfl

def flip (b : Bool) (q y : ℝ) : E := if b then point q y else point y q

theorem fubini (b : Bool) {G : E → ℝ} (hi : Integrable G) :
    Integrable (fun t : ℝ × ℝ => G (flip b t.1 t.2)) (volume.prod volume) ∧
    (∫ q, ∫ y, G (flip b q y)) = ∫ x, G x := by
  have hu := ((split_mp.symm splitE).integrable_comp hi.1).mpr hi
  have he := (split_mp.symm splitE).integral_comp splitE.symm.measurableEmbedding G
  have ha : (fun t : ℝ × ℝ => G (point t.1 t.2)) = G ∘ splitE.symm := by
    funext t
    rcases t with ⟨q,y⟩
    simp [split_inv]
  cases b
  · have hv := (Measure.measurePreserving_swap.integrable_comp hu.1).mpr hu
    simp only [flip,Bool.false_eq_true,if_false]
    refine ⟨?_,?_⟩
    · rw [← ha] at hv
      exact hv
    refine Eq.trans ?_ ((integral_prod_symm _ hu).symm.trans he)
    simp [split_inv]
  simp only [flip,if_true]
  rw [ha]
  refine ⟨hu,?_⟩
  refine Eq.trans ?_ ((integral_prod _ hu).symm.trans he)
  simp [split_inv]
end Planar.LB.Patch
