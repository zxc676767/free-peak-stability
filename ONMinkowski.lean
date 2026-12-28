import ONProject

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

theorem coords (f : Space n →L[ℝ] ℝ) (y : Space n) :
    (∑ i, f (Pi.single i 1)*y i)=f y := by
  have he : (∑ i, Pi.single i (y i) : Space n)=y := by
    ext j
    rw [Finset.sum_apply,Finset.sum_pi_single,if_pos (Finset.mem_univ _)]
  conv_rhs => rw [←he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,←smul_eq_mul,←map_smul,←Pi.single_smul',smul_eq_mul,mul_one]

theorem project_aux [Finite ι] (L M : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) :
    Polytope {x | ∃ y, ∀ i, L i x ≤ h i+M i y} := by
  let R := fun i (k : Fin n) => M i (Pi.single k 1)
  have he : {x | ∃ y, ∀ i, L i x ≤ h i+M i y} = projection L h R Finset.univ := by
    ext x
    simp only [projection,mem_setOf_eq,R,coords]
    rfl
  rw [he]
  exact eliminate _ _ _ _

theorem Polytope.add (ha : Polytope A) (hb : Polytope B) : Polytope (A+B) := by
  obtain ⟨ι,hι,L,h,rfl⟩ := ha
  obtain ⟨κ,hκ,M,b,rfl⟩ := hb
  let D : ι ⊕ κ → Space n →L[ℝ] ℝ := Sum.elim L (fun _ => 0)
  let E : ι ⊕ κ → Space n →L[ℝ] ℝ := Sum.elim L (fun j => -M j)
  let H := Sum.elim h b
  have he : cell L h+cell M b={x | ∃ y, ∀ i, D i x ≤ H i+E i y} := by
    ext x
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      refine ⟨v,?_⟩
      rintro (i|j)
      · change L i (u+v)≤h i+L i v
        rw [map_add]
        exact add_le_add_right (hu i) _
      change 0≤b j+ -M j v
      exact sub_nonneg.mpr (hv j)
    rintro ⟨y,hy⟩
    refine ⟨x-y,?_,y,?_,sub_add_cancel _ _⟩
    · intro i
      rw [map_sub]
      exact sub_le_iff_le_add.mpr (hy (.inl i))
    intro j
    exact sub_nonneg.mp (hy (.inr j))
  rw [he]
  exact project_aux D E H

end Planar.ON
