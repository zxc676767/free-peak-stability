import KGBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

open scoped Pointwise

def middle (A B : Set E) := (1/2:ℝ) • A + (1-1/2:ℝ) • B

theorem Profile.top (P : Profile A) (ht : t ∈ Icc (0:ℝ) 1) :
    (P.left+P.width*t,P.hi t) ∈ A :=
  (P.slice t ht _).mpr ⟨P.edge t ht,le_rfl⟩

theorem Profile.bottom (P : Profile A) (ht : t ∈ Icc (0:ℝ) 1) :
    (P.left+P.width*t,-P.lo t) ∈ A :=
  (P.slice t ht _).mpr ⟨le_rfl,P.edge t ht⟩

theorem Profile.first (P : Profile A) : (P.left,P.hi 0) ∈ A := by
  simpa using P.top (left_mem_Icc.mpr zero_le_one)

theorem Profile.last (P : Profile A) : (P.left+P.width,P.hi 1) ∈ A := by
  simpa using P.top (right_mem_Icc.mpr zero_le_one)

theorem mid_mem {p q : E} (hp : p∈A) (hq : q∈B) :
    (1/2:ℝ) • p + (1-1/2:ℝ) • q ∈ middle A B :=
  ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩

theorem middle_bounds (P : Profile A) (Q : Profile B) {p : E} (hp : p∈middle A B) :
    (P.left+Q.left)/2 ≤ p.1 ∧
    p.1 ≤ (P.left+Q.left)/2 + (P.width+Q.width)/2 := by
  rcases hp with ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  obtain ⟨h₁,h₂⟩ := P.support a ha
  obtain ⟨h₃,h₄⟩ := Q.support b hb
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  constructor <;> linarith

theorem mix_width (P : Profile A) (Q : Profile B) (R : Profile (middle A B)) :
    R.left = (P.left+Q.left)/2 ∧ R.width = (P.width+Q.width)/2 := by
  have h₁ := (middle_bounds P Q R.first).1
  have h₂ := (middle_bounds P Q R.last).2
  have h₃ := (R.support _ (mid_mem P.first Q.first)).1
  have h₄ := (R.support _ (mid_mem P.last Q.last)).2
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at h₁ h₂ h₃ h₄
  constructor <;> linarith

end Planar.KG
