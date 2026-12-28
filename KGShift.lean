import KGArea

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

/-- An elementary bound retaining both endpoints, valid even if the two
intervals fail to intersect. -/
theorem interval_diff (a b u v : ℝ) :
    volume.real (Icc a b \ Icc u v) ≤ |b-v| + |a-u| := by
  have hsub : Icc a b \ Icc u v ⊆ Icc v b ∪ Icc a u := by
    intro x hx
    obtain ⟨⟨ha,hb⟩,h⟩ := hx
    by_cases hv : v ≤ x
    · exact Or.inl ⟨hv,hb⟩
    exact Or.inr ⟨ha,le_of_not_ge (fun hu => h ⟨hu,(not_le.mp hv).le⟩)⟩
  refine (measureReal_mono hsub (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [Real.volume_real_Icc,Real.volume_real_Icc,abs_sub_comm a]
  exact add_le_add (max_le (le_abs_self _) (abs_nonneg _))
    (max_le (le_abs_self _) (abs_nonneg _))

variable (P : Profile A) (Q : Profile B)

def shift (z : ℝ) (p : E) : E :=
  (P.left-(P.width/Q.width)*Q.left,z)+(P.width/Q.width) • p

theorem shift_compact (z : ℝ) : IsCompact (shift P Q z '' B) :=
  Q.compact.image (by unfold shift;fun_prop)

theorem shift_slice (z : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Prod.mk (P.left+P.width*t) ⁻¹' (shift P Q z '' B) =
      Icc (-(-z+(P.width/Q.width)*Q.lo t)) (z+(P.width/Q.width)*Q.hi t) := by
  let r := P.width/Q.width
  have hr : 0<r := div_pos P.pos Q.pos
  have h₁ : r*Q.width=P.width := div_mul_cancel₀ _ Q.pos.ne'
  have h₂ : P.left-r*Q.left+r*(Q.left+Q.width*t) = P.left+P.width*t := by
    linear_combination t * h₁
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    have he₁ : P.left-r*Q.left+r*a=P.left+P.width*t := congrArg Prod.fst he
    have he₂ : z+r*b=y := congrArg Prod.snd he
    have hx : a=Q.left+Q.width*t := by
      apply mul_left_cancel₀ hr.ne'
      linarith only [h₂,he₁]
    subst a
    obtain ⟨hl,hu⟩ := (Q.slice t ht b).mp hp
    change -(-z+r*Q.lo t)≤y ∧ y≤z+r*Q.hi t
    constructor <;> linarith only [he₂,mul_le_mul_of_nonneg_left hl hr.le,
      mul_le_mul_of_nonneg_left hu hr.le]
  rintro ⟨hl,hu⟩
  change -(-z+r*Q.lo t)≤y at hl
  change y≤z+r*Q.hi t at hu
  refine ⟨(Q.left+Q.width*t,(y-z)/r),(Q.slice t ht _).mpr ?_,?_⟩
  · rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr]
    constructor <;> linarith only [hl,hu]
  apply Prod.ext
  · exact h₂
  change z+r*((y-z)/r)=y
  rw [mul_div_cancel₀ _ hr.ne',add_sub_cancel]

end Planar.KG
