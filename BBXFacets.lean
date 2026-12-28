import BBXBase
import BBFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}

open BBF NP

theorem facets (hn : 1<n+1) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (s c β : ℝ) (x : Space (n+1)) :
    (∑ i : Side (n+1), mass ε i *
      (let r := supVal (cut (n+1) η) (normal i) - normal i x -
        β * supVal (NJ.center (cut (n+1) ε) (mark (n+1) ε)) (normal i)
       if i = pole (n+1) then contact (n+1) s c r else ordinary (n+1) s c r)) =
    bill s ε η c β x := by
  have hk := cut_solid hn hε
  have ha (i : Fin (n+1)) := (axes hn hε i).1
  have hb (i : Fin (n+1)) := (axes hn hε i).2
  have ha' (i : Fin (n+1)) := (axes hn hη i).1
  have hb' (i : Fin (n+1)) := (axes hn hη i).2
  have hleft (i : Fin (n+1)) : posNormal (.inl i) = axis i := rfl
  have hright (v : Unit) : posNormal (.inr v) = total (n+1) := rfl
  unfold Side
  rw [Fintype.sum_prod_type_right,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,Fintype.sum_bool,bill,normal,hleft,hright,mass,pole,
    Prod.mk.injEq,Sum.inl.injEq,reduceCtorEq,and_false,not_false_eq_true,
    and_true,if_true,if_false,OP.center_sup hk,ha,hb,ha',hb',(diagonals hn hε).1,
    (diagonals hn hε).2,(diagonals hn hη).1,(diagonals hn hη).2,side,area,
    Nat.add_sub_cancel]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
end Planar.BBX

