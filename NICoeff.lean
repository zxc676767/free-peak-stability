import NIZero
import FGExpansion
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {m : ℕ} {P : Polynomial ℝ} {V : ℝ}

theorem reverse_sum (hd : P.natDegree≤n) (hu : 0<u) (t : ℝ) :
    u^n*P.eval (t/u)=∑ i∈Finset.range (n+1),P.coeff i*t^i*u^(n-i) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hle : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : u^n=u^(n-i)*u^i := by rw [← pow_add,Nat.sub_add_cancel hle]
  rw [he,div_pow]
  field_simp
  ring

def first (n : ℕ) (V : ℝ) (P : Polynomial ℝ) := P.coeff 1/(n*V)
def second (n : ℕ) (V : ℝ) (P : Polynomial ℝ) := 2*P.coeff 2/(n*((n:ℝ)-1)*V)
def tail (V : ℝ) (P : Polynomial ℝ) (i : ℕ) := P.coeff (i+3)/V

theorem poly_formula (hd : P.natDegree≤m+2) (hV : 0<V) (he : P.coeff 0=V)
    (hu : 0<u) (t : ℝ) :
    u^(m+2)*P.eval (t/u) =
      V*FG.poly m (first (m+2) V P) (second (m+2) V P) (tail V P) t u := by
  rw [reverse_sum hd hu,Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
  have htail : (∑ i∈Finset.range m, P.coeff (i+1+1+1)*t^(i+1+1+1)*u^(m+2-(i+1+1+1))) =
      V*(t^3*∑ j∈Finset.range m,tail V P j*t^j*u^(m-1-j)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show i+1+1+1=i+3 by omega,show m+2-(i+3)=m-1-i by omega,pow_add]
    unfold tail
    field_simp
    ring
  rw [htail,he,FG.poly,first,second]
  simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.add_sub_cancel_right,
    show m+2-1=m+1 by omega,show 0+1+1=2 by decide,pow_zero,pow_one,mul_one]
  push_cast
  rw [show (m:ℝ)+2-1=m+1 by ring]
  field_simp
  ring

end Planar.NI
