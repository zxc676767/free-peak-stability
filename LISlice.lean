import LIBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LI

variable {n : ℕ} {A B : Set (E n)} {x y : Z n} {a b t u v z : ℝ}

theorem concaveHi (ha : IsCompact A) (ca : Convex ℝ A) : ConcaveOn ℝ (base A) (hi A) := by
  refine ⟨base_convex ca,?_⟩
  intro x hx y hy a b ha' hb' h
  exact (bounds ha (x:=a • x + b • y) (t:=a*hi A x+b*hi A y)
    (ca (top ha hx) (top ha hy) ha' hb' h)).2

theorem concaveLo (ha : IsCompact A) (ca : Convex ℝ A) : ConcaveOn ℝ (base A) (lo A) := by
  refine ⟨base_convex ca,?_⟩
  intro x hx y hy a b ha' hb' h
  have he := (bounds ha (x:=a • x + b • y) (t:=a*(-lo A x)+b*(-lo A y))
    (ca (bottom ha hx) (bottom ha hy) ha' hb' h)).1
  simp only [smul_eq_mul]
  linarith only [he]

theorem middle_compact (ha : IsCompact A) (hb : IsCompact B) : IsCompact (middle A B) :=
  (ha.smul _).add (hb.smul _)

theorem middle_convex (ca : Convex ℝ A) (cb : Convex ℝ B) : Convex ℝ (middle A B) :=
  (ca.smul _).add (cb.smul _)

theorem mid_mem {p q : E n} (hp : p∈A) (hq : q∈B) :
    (1/2:ℝ) • p + (1/2:ℝ) • q ∈ middle A B := by
  rw [middle,show (1-1/2:ℝ)=1/2 by norm_num]
  exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩

theorem middle_base (ca : Convex ℝ A) (h : base A = base B) :
    base (middle A B) = base A := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    have hp' : p.1 ∈ base A := mem_image_of_mem Prod.fst hp
    have hq' : q.1 ∈ base A := by rw [h];exact mem_image_of_mem Prod.fst hq
    exact base_convex ca hp' hq' (a:=1/2) (b:=1-1/2) (by norm_num) (by norm_num) (by norm_num)
  intro x hx
  obtain ⟨u,hu⟩ := fiber_nonempty hx
  obtain ⟨v,hv⟩ := fiber_nonempty (show x∈base B by rwa [← h])
  refine ⟨_,mid_mem (show (x,u)∈A from hu) (show (x,v)∈B from hv),?_⟩
  change (1/2:ℝ) • x + (1/2:ℝ) • x=x
  rw [← add_smul,show (1/2+1/2:ℝ)=1 by norm_num,one_smul]

theorem midHi (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B) (cb : Convex ℝ B)
    (h : base A = base B) :
    ∀ x∈base A, ∀ y∈base A, (1/2:ℝ)*hi A x+(1/2:ℝ)*hi B y ≤
      hi (middle A B) ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
  intro x hx y hy
  have hy' : y∈base B := by rwa [← h]
  have hh := mid_mem (top ha hx) (top hb hy')
  have hz := mem_image_of_mem Prod.fst hh
  exact ((slice (middle_compact ha hb) (middle_convex ca cb) hz
    ((1/2:ℝ)*hi A x+(1/2:ℝ)*hi B y)).mp hh).2

theorem midLo (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B) (cb : Convex ℝ B)
    (h : base A = base B) :
    ∀ x∈base A, ∀ y∈base A, (1/2:ℝ)*lo A x+(1/2:ℝ)*lo B y ≤
      lo (middle A B) ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
  intro x hx y hy
  have hy' : y∈base B := by rwa [← h]
  have hh := mid_mem (bottom ha hx) (bottom hb hy')
  have hz := mem_image_of_mem Prod.fst hh
  have he := ((slice (middle_compact ha hb) (middle_convex ca cb) hz
    ((1/2:ℝ)*(-lo A x)+(1/2:ℝ)*(-lo B y))).mp hh).1
  change -lo (middle A B) ((1/2:ℝ) • x + (1/2:ℝ) • y) ≤ _ at he
  linarith only [he]

end Planar.LI
