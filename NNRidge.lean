import NNWeight
import NNProper

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+1+1) →L[ℝ] ℝ}
  {q : Space (n+1+1)} {P : Polynomial ℝ}

namespace Frame

/-- Recursively measured ridge weight. Parallel rows contribute zero.
The first coordinate change accounts for the facet Jacobian, and the
second for the induced linear form within that facet. -/
def ridge (F : Frame (A i)) (h : ι → ℝ) (j : {j // j≠i}) :=
  weight F.rows (F.ht h) j / F.jac

theorem rate_eq (hk : IsCompact (cell A h)) (hi : ∀ i, Facet A h i)
    (F : Frame (A i)) (d : ι → ℝ) :
    F.rate h d = ∑ j : {j // j≠i}, (d j-d i*F.coef j)*F.ridge h j := by
  obtain ⟨x,hx⟩ := F.strict (hi i)
  obtain ⟨Q,hQ⟩ := original (F.compact hk) hx (F.ht d)
  have hu := full_first (F.compact hk) hx (fun _ G => ridge_proper hi F G) (F.ht d)
  have ht : Q.coeff 1=∑ j, F.ht d j*weight F.rows (F.ht h) j := by
    refine tendsto_nhds_unique (hQ.limit.congr ?_) hu
    intro t
    rw [zero_smul,add_zero]
  rw [rate,(F.rate_of_poly hQ).derivWithin (uniqueDiffWithinAt_Ioi _),ht,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ridge,mul_div_assoc]
  rfl

end Frame

def linear (F : ∀ i, Frame (A i)) (h d : ι → ℝ) :=
  ∑ i, d i*(F i).area h

def quadratic (F : ∀ i, Frame (A i)) (h d : ι → ℝ) :=
  ∑ i, d i*(∑ j : {j // j≠i}, (d j-d i*(F i).coef j)*(F i).ridge h j)

/-- The oriented double sum equals twice the second coefficient.
No condition on the numbers of meeting facets at vertices is used. -/
theorem ridge_formula (hk : IsCompact (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (F : ∀ i, Frame (A i))
    (hP : Local (fun t => volume.real (cell A (h+t • d))) P) :
    P.coeff 1=linear F h d ∧ 2*P.coeff 2=quadratic F h d := by
  refine ⟨coeff_one F hk hp hi hP,?_⟩
  rw [coeff_two F hk hp hi hP,quadratic]
  exact Finset.sum_congr rfl fun i _ => congrArg (d i*·) ((F i).rate_eq hk hi d)

end Planar.NN
