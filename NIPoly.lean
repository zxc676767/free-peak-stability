import NIBase
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open Polynomial

/-- Polynomial on the open positive ray. Intermediate sections can
vanish identically and need not have interior. -/
def Poly (n : ℕ) (f : ℝ → ℝ) :=
    ∃ p : Polynomial ℝ, p.natDegree≤n ∧ ∀ t>0, p.eval t=f t

variable {f g a₁ b₁ : ℝ → ℝ}

theorem Poly.const (n : ℕ) (r : ℝ) : Poly n (fun _ => r) :=
  ⟨C r,by simp,fun _ _ => by simp⟩

theorem Poly.congr (hf : Poly n f) (he : ∀ t>0, f t=g t) : Poly n g := by
  obtain ⟨p,hp,he'⟩ := hf
  exact ⟨p,hp,fun t ht => (he' t ht).trans (he t ht)⟩

theorem Poly.sum_sub (hf : Poly n f) (hg : Poly n g) (ha : Poly n a₁)
    (he : ∀ t>0, b₁ t+a₁ t=f t+g t) : Poly n b₁ := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  obtain ⟨r,hr,er⟩ := ha
  refine ⟨p+q-r,natDegree_sub_le _ _ |>.trans (max_le
    ((natDegree_add_le ..).trans (max_le hp hq)) hr),?_⟩
  intro t ht
  rw [eval_sub,eval_add,ep t ht,eq t ht,er t ht,← he t ht,add_sub_cancel_right]

theorem Poly.scale (hf : Poly n f) (c a b : ℝ) :
    Poly (n+1) (fun t => (a+t*b)*(c*f t)) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨(C a+X*C b)*(C c*p),?_,?_⟩
  · have ha : (C a+X*C b).natDegree≤1 := (natDegree_add_le ..).trans
      (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))
    have hb : (C c*p).natDegree≤n := (natDegree_mul_le ..).trans (by simpa using hp)
    exact (natDegree_mul_le ..).trans ((Nat.add_le_add ha hb).trans_eq (Nat.add_comm _ _))
  intro t ht
  simp only [eval_mul,eval_add,eval_C,eval_X,he t ht]

end Planar.NI
