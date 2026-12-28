import LWClassify
import HBBox

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

open HB

def edges (n : ℕ) (a b : ℝ) : Fin (n+2) → ℝ :=
  Fin.cons a (Fin.cons b (fun _ => 1))

def box2 (n : ℕ) (a b : ℝ) := rect (fun _ => 0) (edges n a b)

theorem edges_nn (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (fun _ => (0:ℝ)) ≤ edges n a b := by
  intro i
  cases i using Fin.cases
  · simpa [edges] using ha.le
  next i =>
    cases i using Fin.cases
    · simpa [edges] using hb.le
    simp [edges]

theorem box_vol (n : ℕ) (ha : 0<a) (hb : 0<b) :
    volume.real (box2 n a b) = a*b := by
  rw [box2,rect_vol (edges_nn n ha hb)]
  simp [edges,Fin.prod_univ_succ]

theorem box_solid (n : ℕ) (ha : 0<a) (hb : 0<b) : PR.Solid (box2 n a b) := by
  refine ⟨rect_compact ..,?_,(mul_pos ha hb).trans_eq (box_vol n ha hb).symm⟩
  intro x hx y hy u v hu hv h i
  exact convex_Icc (𝕜:=ℝ) _ _ (hx i) (hy i) hu hv h

theorem edge_mix (n : ℕ) (a b t : ℝ) (i : Fin (n+2)) :
    t*edges n 1 1 i+(1-t)*edges n a b i =
      edges n (t+(1-t)*a) (t+(1-t)*b) i := by
  cases i using Fin.cases
  · simp [edges]
  next i =>
    cases i using Fin.cases
    · simp [edges]
    simp [edges]

theorem mix_sub (n : ℕ) (a b : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    JS.mix (box2 n 1 1) (box2 n a b) t ⊆ box2 n (t+(1-t)*a) (t+(1-t)*b) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ i
  change t*x i+(1-t)*y i ∈ Icc 0 (edges n _ _ i)
  have ht' := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg ht.1 (hx i).1) (mul_nonneg ht' (hy i).1),?_⟩
  rw [← edge_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ht.1)
    (mul_le_mul_of_nonneg_left (hy i).2 ht')

end Planar.LW
