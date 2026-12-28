import NNStep
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] (F : ∀ i, Frame (D i)) {q : Space (n+1)}

def mark (d : ι → ℝ) (S : Finset ι) := fun i => if i∈S then d i else 0

theorem partial_sum (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i) (d : ι → ℝ) (S : Finset ι) :
    Tendsto (step D h 0 (mark d S)) (𝓝[>] 0) (𝓝 (∑ i∈S, d i*(F i).area h)) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : mark d ∅=0 := by ext; simp [mark]
    rw [he]
    unfold step
    simp [tendsto_const_nhds]
  | @insert i S hn ih =>
    have he : ∀ j, j≠i → mark d S j=mark d (insert i S) j := by
      intro j hj
      simp [mark,hj]
    have ht := (F i).single hk hp (hi i) he
    rw [show mark d (insert i S) i=d i by simp [mark],
      show mark d S i=0 by simp [mark,hn],sub_zero] at ht
    rw [Finset.sum_insert hn]
    refine (ht.add ih).congr ?_
    intro t
    unfold step
    ring

theorem first (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i) (d : ι → ℝ) :
    Tendsto (fun t : ℝ => (volume.real (cell D (h+t • d))-volume.real (cell D h))/t)
      (𝓝[>] 0) (𝓝 (∑ i, d i*(F i).area h)) := by
  have hu := partial_sum F hk hp hi d Finset.univ
  rw [show mark d Finset.univ=d by ext; simp [mark]] at hu
  unfold step at hu
  simpa only [smul_zero,add_zero] using hu

end Planar.NN
