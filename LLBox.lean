import LLResult
import HISquare

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

def split (n : ℕ) : Space (n+1) ≃ᵐ LI.E n :=
  (EuclideanSpace.measurableEquiv (Fin (n+1))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).trans
      (((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin n)).symm).trans
        (MeasurableEquiv.prodComm)))

def coord (n : ℕ) : Space (n+1) ≃L[ℝ] LI.E n :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (split n).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coord_head (x : Space (n+1)) : (coord n x).2 = x 0 := rfl

theorem coord_tail (x : Space (n+1)) (i : Fin n) : (coord n x).1 i = x i.succ := by
  change x ((0:Fin (n+1)).succAbove i) = x i.succ
  simp

theorem coord_mp (n : ℕ) : MeasurePreserving (coord n).symm volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)))
  exact MeasurePreserving.symm (split n) (Measure.measurePreserving_swap.comp
    (h.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))))))

def square (n : ℕ) (t : ℝ) : Set (LI.Z n) := {x | ∀ i, x i ∈ Icc (0:ℝ) t}

theorem projected_box (n : ℕ) (ha : 0≤a) (ht : 0<t) :
    LI.base ((coord n).symm ⁻¹' HB.box n a t) = square n t := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩ i
    have hh := (HB.mem_box.mp (show (coord n).symm p ∈ HB.box n a t from hp)) i.succ
    rw [← coord_tail ((coord n).symm p) i,ContinuousLinearEquiv.apply_symm_apply,HB.side,if_neg (Fin.succ_ne_zero _)] at hh
    exact hh
  intro hx
  refine ⟨(x,0),?_,rfl⟩
  rw [mem_preimage,HB.mem_box,Fin.forall_fin_succ]
  constructor
  · rw [← coord_head ((coord n).symm (x,0)),ContinuousLinearEquiv.apply_symm_apply,HB.side,if_pos rfl]
    exact ⟨le_rfl,add_nonneg ht.le ha⟩
  intro i
  rw [← coord_tail ((coord n).symm (x,0)) i,ContinuousLinearEquiv.apply_symm_apply,HB.side,if_neg (Fin.succ_ne_zero _)]
  exact hx i

end Planar.LL
