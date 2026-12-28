import BBFMeasure
import BBFShadow
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}


theorem box_iff (i : Fin (n+1)) (x : Space (n+1)) :
    x∈box (n+1) ↔ (coord i x).1∈Icc (-1:ℝ) 1 ∧ (coord i x).2∈box n :=
  i.forall_iff_succAbove (P:=fun j => x j∈Icc (-1:ℝ) 1)

theorem box_bounds {x : Space n} (h : x∈box n) : -(n:ℝ) ≤ total n x ∧ total n x ≤ n := by
  rw [total_apply]
  constructor
  · simpa using (Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => show (-1:ℝ) ≤ x j from (h j).1))
  simpa using (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => show x j ≤ (1:ℝ) from (h j).2))

theorem axis_surface (i : Fin (n+1)) (hε : ε∈Ioo (0:ℝ) 1) :
    surface (cut (n+1) ε) (coord i) 1 = faceAxis n ε := by
  ext y
  change (coord i).symm (1,y)∈cut (n+1) ε ↔ _
  rw [cut,mem_inter_iff,box_iff i,mem_setOf,coord_total i,
    ContinuousLinearEquiv.apply_symm_apply,abs_le]
  simp only [BAV.width,Nat.cast_add,Nat.cast_one,faceAxis,mem_inter_iff,mem_setOf_eq,
    mem_Icc]
  constructor
  · exact fun h => ⟨h.1.2,by linarith only [h.2.2]⟩
  exact fun h => ⟨⟨by norm_num,h.1⟩,by linarith only [(box_bounds h.1).1,hε.2],
    by linarith only [h.2]⟩

theorem diag_surface (n : ℕ) (hε : ε∈Ioo (0:ℝ) 1) :
    surface (cut (n+1) ε) (diag n) (BAV.width (n+1) ε) = faceCut n ε := by
  ext y
  let x := (diag n).symm (BAV.width (n+1) ε,y)
  have ht : total (n+1) x = BAV.width (n+1) ε := by
    rw [←diag_head]
    simp [x]
  have hv : (coord 0 x).2 = y := by
    change (diag n x).2 = y
    simp [x]
  have he := coord_total 0 x
  rw [ht,hv] at he
  have hw : 0 ≤ BAV.width (n+1) ε := by
    simp only [BAV.width,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) n,hε.2]
  change x∈cut (n+1) ε ↔ _
  rw [cut,mem_inter_iff,box_iff 0,hv,mem_setOf,ht,abs_of_nonneg hw]
  simp only [BAV.width,Nat.cast_add,Nat.cast_one,faceCut,mem_inter_iff,mem_setOf_eq,
    mem_Icc] at he ⊢
  constructor
  · exact fun h => ⟨h.1.2,by linarith only [he,h.1.1.2]⟩
  exact fun h => ⟨⟨⟨by linarith only [he,hε.2,(box_bounds h.1).2],
    by linarith only [he,h.2]⟩,h.1⟩,le_rfl⟩

def reflect (e : NI.Chart n) : NI.Chart n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => e (-x)
      invFun := fun y => -(e.symm y)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by simp [add_comm]
      map_smul' := fun a x => by simp }

theorem reflect_jac {e : NI.Chart n} (he : Jacobian e 1) : Jacobian (reflect e) 1 := by
  intro K hk
  have hh : reflect e '' K=e '' (-K) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-x,by simpa,rfl⟩
    rintro ⟨x,hx,rfl⟩
    refine ⟨-x,hx,?_⟩
    change e (- -x)=e x
    rw [neg_neg]
  rw [hh,he _ hk.neg]
  simp [Measure.real]

theorem reflect_surface (e : NI.Chart n) (h : ℝ) :
    surface (cut (n+1) ε) (reflect e) h = surface (cut (n+1) ε) e h := by
  ext x
  change -(e.symm (h,x))∈cut (n+1) ε ↔ e.symm (h,x)∈cut (n+1) ε
  exact ⟨fun h => by simpa using cut_neg h,cut_neg⟩

end Planar.BBF