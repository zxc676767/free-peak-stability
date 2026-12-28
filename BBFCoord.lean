import BBFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}

def split (i : Fin (n+1)) : Space (n+1) ≃ᵐ Split n :=
  (EuclideanSpace.measurableEquiv (Fin (n+1))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin n)).symm))

def coord (i : Fin (n+1)) : NI.Chart n :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (split i).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coord_head (i : Fin (n+1)) (x : Space (n+1)) :
    (coord i x).1=x i := rfl

theorem coord_tail (i : Fin (n+1)) (x : Space (n+1)) (j : Fin n) :
    (coord i x).2 j=x (i.succAbove j) := rfl

theorem coord_total (i : Fin (n+1)) (x : Space (n+1)) :
    total (n+1) x = (coord i x).1+total n (coord i x).2 := by
  simp only [total_apply,coord_head,coord_tail]
  exact Fin.sum_univ_succAbove _ i

theorem coord_mp (i : Fin (n+1)) : MeasurePreserving (coord i) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)))
  exact h.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))))

theorem coord_jac (i : Fin (n+1)) : Jacobian (coord i) 1 := by
  intro K hk
  have hh := (coord_mp i).measure_preimage
    (hk.image (coord i).continuous).measurableSet.nullMeasurableSet
  rw [Set.preimage_image_eq _ (coord i).injective] at hh
  rw [one_mul,Measure.real,←hh]
  rfl

def shear (n : ℕ) : Split n ≃L[ℝ] Split n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1+total n p.2,p.2)
      invFun := fun p => (p.1-total n p.2,p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => by simp [add_add_add_comm]
      map_smul' := fun a p => by simp [mul_add] }

theorem shear_volume (U : Set (Split n)) (hu : IsCompact U) :
    volume (shear n '' U)=volume U := by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (hu.image (shear n).continuous).measurableSet,
    Measure.prod_apply_symm hu.measurableSet]
  apply lintegral_congr
  intro y
  have he : (fun x => (x,y)) ⁻¹' (shear n '' U) =
      (fun x => x+ -total n y) ⁻¹' ((fun x => (x,y)) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,hab,he⟩
      change (a+total n b,b)=(x,y) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa only [mem_preimage,add_neg_cancel_right] using hab
    intro h
    refine ⟨(x+ -total n y,y),h,?_⟩
    change (x+ -total n y + total n y,y)=(x,y)
    simp
  rw [he,measure_preimage_add_right]

def diag (n : ℕ) : NI.Chart n := (coord (0 : Fin (n+1))).trans (shear n)

theorem diag_head (x : Space (n+1)) : (diag n x).1=total (n+1) x :=
  (coord_total 0 x).symm

theorem diag_jac (n : ℕ) : Jacobian (diag n) 1 := by
  intro K hk
  have h : diag n '' K = shear n '' (coord 0 '' K) := by rw [image_image];rfl
  rw [h,Measure.real,shear_volume _ (hk.image (coord 0).continuous)]
  exact coord_jac 0 _ hk

end Planar.BBF
