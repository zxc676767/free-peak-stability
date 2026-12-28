import NIChart

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

theorem cone_mono {A B : Set (Space n)} (h : A ⊆ B) : cone (n:=n) A ⊆ cone B := by
  rintro x (rfl|⟨t,ht,y,hy,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨t,ht,y,h hy,rfl⟩

theorem face_mono {J : Set ι} (hi : I ⊆ J) :
    face L h J ⊆ face L h I := fun _ hx => ⟨hx.1,fun _ hj => hx.2 _ (hi hj)⟩

theorem common {i j : ι} (hi : 0<h i) (hj : 0<h j)
    (hx : x∈cone (face L h (insert i I))) (hy : x∈cone (face L h (insert j I))) :
    x∈cone (face L h (insert j (insert i I))) := by
  rcases hx with hx|⟨a,ha,p,hp,he⟩
  · exact Or.inl hx
  rcases hy with hy|⟨b,hb,q,hq,hf⟩
  · exact Or.inl hy
  by_cases h : x=0
  · exact Or.inl h
  have ha' : a ≠ 0 := fun h₀ => h (by rw [←he,h₀,zero_smul])
  have hub (k : ι) : a*L k p=b*L k q := by
    simpa only [map_smul,smul_eq_mul] using congrArg (L k) (he.trans hf.symm)
  have hl := hub i
  have hu := hub j
  rw [hp.2 _ (mem_insert i I)] at hl
  rw [hq.2 _ (mem_insert j I)] at hu
  have heq : a=b := le_antisymm
    (le_of_mul_le_mul_right (hl.trans_le (mul_le_mul_of_nonneg_left (hq.1 i) hb.1)) hi)
    (le_of_mul_le_mul_right (hu.symm.trans_le (mul_le_mul_of_nonneg_left (hp.1 j) ha.1)) hj)
  subst b
  have ep := smul_right_injective (Space n) ha' (he.trans hf.symm)
  subst q
  refine Or.inr ⟨a,ha,p,⟨hp.1,?_⟩,he⟩
  rintro k (rfl|hk)
  · exact hq.2 _ (mem_insert _ _)
  exact hp.2 _ hk

def pieces (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (I T : Set ι) :=
  {x | x=0 ∨ ∃ i∈T, x∈cone (face L h (insert i I))}

theorem pieces_zero : pieces L h I ∅ = {0} := by ext; simp [pieces]

theorem pieces_ins (i : ι) (T : Set ι) :
    pieces L h I (insert i T) = cone (face L h (insert i I)) ∪ pieces L h I T := by
  ext x
  constructor
  · rintro (h₀|⟨j,rfl|hj,hx⟩)
    · exact Or.inr (Or.inl h₀)
    · exact Or.inl hx
    exact Or.inr (Or.inr ⟨j,hj,hx⟩)
  rintro (h₁|h₀|⟨j,hj,hx⟩)
  · exact Or.inr ⟨i,mem_insert _ _,h₁⟩
  · exact Or.inl h₀
  exact Or.inr ⟨j,Or.inr hj,hx⟩

theorem pieces_inter {i : ι} {T : Set ι} (hi : 0<h i) (ht : ∀ j∈T, 0<h j) :
    cone (face L h (insert i I)) ∩ pieces L h I T = pieces L h (insert i I) T := by
  ext x
  constructor
  · rintro ⟨hx,h₀|⟨j,hj,hy⟩⟩
    · exact Or.inl h₀
    exact Or.inr ⟨j,hj,common hi (ht j hj) hx hy⟩
  rintro (h₀|⟨j,hj,hx⟩)
  · exact ⟨Or.inl h₀,Or.inl h₀⟩
  refine ⟨cone_mono (face_mono (subset_insert _ _)) hx,Or.inr ⟨j,hj,?_⟩⟩
  exact cone_mono (face_mono (insert_subset_insert (subset_insert _ _))) hx

theorem pieces_cp (hk : IsCompact (cell L h)) (I : Set ι) {T : Set ι} (ht : T.Finite) :
    IsCompact (pieces L h I T) := by
  induction T,ht using Set.Finite.induction_on with
  | empty => rw [pieces_zero];exact isCompact_singleton
  | @insert i s _ _ ih =>
    rw [pieces_ins]
    exact (compact_cone (compact_face hk _)).union ih

end Planar.NI
