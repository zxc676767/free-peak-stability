import PRFamily

/-! Exact interpolation and uniqueness of the body and center for a
nonconstant affine branch. The reference body may be asymmetric. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref
variable {n : ℕ} {s c x y t a b : ℝ} {f : Space n → ℝ} {J : Set ℝ}
variable {H K : Set (Space n)} {z w : Space n}

theorem AffineRange.exact_mix (h : AffineRange s c f J) (hn : 0 < n)
    (hx : x ∈ J) (hy : y ∈ J) (ht : t ∈ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a+b = 1)
    (hm : a*T s x + b*T s y = T s t) :
    level f t = {v | ∃ p ∈ level f x, ∃ q ∈ level f y, a • p + b • q = v} := by
  refine Subset.antisymm ?_ ?_
  · obtain ⟨z,H,_,_,he⟩ := h.model hn ⟨x,hx⟩
    rw [he _ hx,he _ hy,he _ ht]
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,mem_image_of_mem _ hv,_,mem_image_of_mem _ hv,?_⟩
    ext i
    simp [BP.high]
    linear_combination (v i) * hm + (z i + c*v i)*hw
  rintro _ ⟨p,hp,q,hq,rfl⟩
  exact h.law.level_mix ha hb hw hm _ hp _ hq

theorem scaled_pair {u v : ℝ} (hv : 0 < v) :
    (fun x => z + u • x) '' H = dilate ((fun x => z + v • x) '' H) z (u/v) := by
  rw [dilate,image_image]
  refine congrArg (fun p : Space n → Space n => p '' H) ?_
  funext p
  simp only [hom,smul_add,smul_smul,div_mul_cancel₀ _ hv.ne']
  rw [add_right_comm,← add_smul,add_sub_cancel,one_smul]

theorem AffineRange.unique (h : AffineRange s c f J) (hnj : J.Nontrivial)
    (he : ∀ t ∈ J, level f t = (fun v => z + BP.high s c t • v) '' H)
    (he' : ∀ t ∈ J, level f t = (fun v => w + BP.high s c t • v) '' K) :
    z = w ∧ H = K := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hnj.exists_lt
  have hr := h.ratio hx hy hxy
  have e : z = w := by
    apply (h.body hy).center_unique ⟨hr.1.le,hr.2⟩
    trans level f x
    · rw [he _ hy,he _ hx,← scaled_pair (h.radius _ hy)]
    rw [he' _ hy,he' _ hx,← scaled_pair (h.radius _ hy)]
  subst w
  refine ⟨rfl,?_⟩
  have hi : Function.Injective (fun v : Space n => z + BP.high s c x • v) := by
    intro p q heq
    exact smul_right_injective _ (h.radius _ hx).ne' (add_left_cancel heq)
  exact (Set.image_injective.mpr hi) ((he _ hx).symm.trans (he' _ hx))

end Planar.PR
