import ONScalar

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

/-- Finite halfspace representation. The number of inequalities and
their normals are part of the conclusion of elimination. -/
def Polytope (A : Set (Space n)) := ∃ (ι : Type) (_ : Finite ι)
  (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ), A=cell L h

def projection (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ)
    (R : ι → κ → ℝ) (S : Finset κ) :=
  {x | ∃ y : κ → ℝ, ∀ i, L i x ≤ h i+∑ j∈S, R i j*y j}

def reduce (L : ι → Space n →L[ℝ] ℝ) (d : ι → ℝ) : Elim d → Space n →L[ℝ] ℝ :=
  Sum.elim (fun i => L i) (fun p => (d p.val.1)⁻¹ • L p.val.1-(d p.val.2)⁻¹ • L p.val.2)

def lower (R : ι → κ → ℝ) (d : ι → ℝ) (p : Elim d) (j : κ) :=
  combine d (fun i => R i j) p

theorem reduced (R : ι → κ → ℝ) (S : Finset κ) (y : κ → ℝ) (p : Elim d) :
    combine d (fun i => L i x-(h i+∑ j∈S, R i j*y j)) p =
    reduce L d p x-(combine d h p+∑ j∈S, lower R d p j*y j) := by
  rcases p with i|p
  · rfl
  simp only [reduce,lower,combine,Sum.elim_inr,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    div_mul_eq_mul_div,← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

theorem eliminate [Finite ι] (S : Finset κ) (L : ι → Space n →L[ℝ] ℝ)
    (h : ι → ℝ) (R : ι → κ → ℝ) : Polytope (projection L h R S) := by
  induction S using Finset.induction_on generalizing ι with
  | empty =>
    refine ⟨ι,inferInstance,L,h,?_⟩
    ext x
    simp [projection,cell]
  | @insert k S hk ih =>
    let d : ι → ℝ := fun i => R i k
    suffices projection L h R (insert k S)=projection (reduce L d) (combine d h) (lower R d) S by
      rw [this];exact ih _ _ _
    ext x
    have aux (y : κ → ℝ) :
        (∃ t, ∀ i, L i x-(h i+∑ j∈S, R i j*y j)≤d i*t) ↔
        ∀ p, reduce L d p x≤combine d h p+∑ j∈S, lower R d p j*y j := by
      rw [scalar]
      simp_rw [reduced,sub_nonpos]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,(aux y).mp ⟨y k,fun i => ?_⟩⟩
      have hu := hy i
      rw [Finset.sum_insert hk] at hu
      unfold d
      linarith only [hu]
    rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := (aux y).mpr hy
    refine ⟨Function.update y k t,fun i => ?_⟩
    rw [Finset.sum_insert hk,Function.update_self]
    have he : (∑ j∈S, R i j*(Function.update y k t) j)=∑ j∈S, R i j*y j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j≠k from
        fun he => hk (he ▸ hj))]
    rw [he]
    have hu := ht i
    unfold d at hu
    linarith only [hu]

end Planar.ON
