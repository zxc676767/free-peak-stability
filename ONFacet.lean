import NNInterior

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

/-- Essential rows precisely have strict witnesses against all other
rows in a full-dimensional bounded system. -/
def Essential (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) :=
  ∀ i, ∃ x, h i<L i x ∧ ∀ j, j≠i → L j x≤h j

theorem Essential.facets (he : Essential L h) (hk : PR.Solid (cell L h)) :
    (∃ p, ∀ i, L i p<h i) ∧ ∀ i, Facet L h i := by
  have hr : NN.Proper L h := fun i =>
    let ⟨x,hx,_⟩ := he i
    ⟨x,hx.ne'⟩
  obtain ⟨p,hp⟩ := NN.exists_strict hk.compact hr hk.pos.ne'
  refine ⟨⟨p,hp⟩,fun i => ?_⟩
  obtain ⟨x,hx,hs⟩ := he i
  let t := (h i-L i p)/(L i x-L i p)
  have h₀ := sub_pos.mpr ((hp i).trans hx)
  have ht : 0<t := div_pos (sub_pos.mpr (hp i)) h₀
  have hu : t<1 := (div_lt_one h₀).mpr (sub_lt_sub_right hx _)
  refine ⟨t • x+(1-t) • p,?_,?_⟩
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h : t*(L i x-L i p)=h i-L i p := div_mul_cancel₀ _ h₀.ne'
    linarith only [h]
  intro j hj
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hs j hj) ht.le,
    mul_lt_mul_of_pos_left (hp j) (sub_pos.mpr hu)]

theorem minimal [Finite ι] (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (D : κ → Space n →L[ℝ] ℝ) (b : κ → ℝ),
      cell L h=cell D b ∧ Essential D b := by
  letI := Fintype.ofFinite ι
  let keep (S : Finset ι) := ∀ x, (∀ i∈S, L i x≤h i) → x∈cell L h
  have hn : (Finset.univ.powerset.filter keep).Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _),
      fun _ ha i => ha i (Finset.mem_univ i)⟩⟩
  obtain ⟨S,hS,hs⟩ := Finset.exists_min_image _ Finset.card hn
  refine ⟨S,inferInstance,fun i => L i, fun i => h i,?_,?_⟩
  · ext x
    exact ⟨fun hx i => hx i, fun hx => (Finset.mem_filter.mp hS).2 x fun i hi => hx ⟨i,hi⟩⟩
  intro i
  have hu : ¬keep (S.erase i.val) := by
    intro hk
    exact not_le.mpr (Finset.card_erase_lt_of_mem i.property)
      (hs _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hk⟩))
  unfold keep at hu
  push_neg at hu
  obtain ⟨x,hx,hy⟩ := hu
  refine ⟨x,lt_of_not_ge (fun hh => hy ((Finset.mem_filter.mp hS).2 x ?_)),?_⟩
  · intro j hj
    by_cases he : j=i.val
    · subst j; exact hh
    exact hx j (Finset.mem_erase.mpr ⟨he,hj⟩)
  intro j hj
  exact hx j (Finset.mem_erase.mpr ⟨fun he => hj (Subtype.ext he),j.property⟩)

end Planar.ON
