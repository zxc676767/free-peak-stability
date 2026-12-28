import KGExtremes

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

/-- The interval description before concavity and measurability are deduced.
Outside the horizontal projection we extend the profiles by zero. -/
structure Strip (A : Set E) where
  left : ℝ
  width : ℝ
  pos : 0<width
  hi : ℝ → ℝ
  lo : ℝ → ℝ
  compact : IsCompact A
  convex : Convex ℝ A
  support : ∀ p ∈ A, p.1 ∈ Icc left (left+width)
  edge : ∀ t ∈ Icc (0:ℝ) 1, -lo t ≤ hi t
  slice : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, (left+width*t,y) ∈ A ↔ y ∈ Icc (-lo t) (hi t)
  outside : ∀ t ∉ Icc (0:ℝ) 1, hi t=0 ∧ lo t=0

theorem strip_exists (ha : IsCompact A) (hc : Convex ℝ A) (hv : 0<volume.real A) :
    Nonempty (Strip A) := by
  obtain ⟨a,r,hr,h⟩ := horizontal ha hc hv
  have hx (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : a+r*t ∈ Prod.fst '' A := by
    rwa [h,in_range hr]
  have he (t : ℝ) : ∃ l u : ℝ,
      (t∉Icc (0:ℝ) 1 → u=0 ∧ l=0) ∧
      (t∈Icc (0:ℝ) 1 → l≤u ∧ ∀ y : ℝ, (a+r*t,y) ∈ A ↔ y ∈ Icc l u) := by
    by_cases ht : t∈Icc (0:ℝ) 1
    · obtain ⟨l,u,hu,hlu⟩ := vertical ha hc (hx t ht)
      exact ⟨l,u,fun h' => (h' ht).elim,fun _ => ⟨hu,hlu⟩⟩
    exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,fun h' => (ht h').elim⟩
  choose l u hu using he
  refine ⟨a,r,hr,u,fun t => -l t,ha,hc,?_,?_,?_,?_⟩
  · intro p hp
    rw [← h]
    exact mem_image_of_mem _ hp
  · intro t ht
    simpa only [neg_neg] using ((hu t).2 ht).1
  · intro t ht
    simpa only [neg_neg] using ((hu t).2 ht).2
  intro t ht
  obtain ⟨hu',hl⟩ := (hu t).1 ht
  exact ⟨hu',by simp only [hl,neg_zero]⟩

namespace Strip
variable (P : Strip A)

theorem top (ht : t∈Icc (0:ℝ) 1) : (P.left+P.width*t,P.hi t) ∈ A :=
  (P.slice t ht _).mpr ⟨P.edge t ht,le_rfl⟩

theorem bottom (ht : t∈Icc (0:ℝ) 1) : (P.left+P.width*t,-P.lo t) ∈ A :=
  (P.slice t ht _).mpr ⟨le_rfl,P.edge t ht⟩

theorem combo (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (hx : (P.left+P.width*t,x) ∈ A) (hy : (P.left+P.width*u,y) ∈ A)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a*x+b*y ∈ Icc (-P.lo (a*t+b*u)) (P.hi (a*t+b*u)) := by
  have hv : a*t+b*u ∈ Icc (0:ℝ) 1 := convex_Icc (𝕜:=ℝ) _ _ ht hu ha hb hab
  have hm := P.convex hx hy ha hb hab
  apply (P.slice _ hv _).mp
  convert hm using 1
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -P.left * hab
  rfl

theorem concaveHi : ConcaveOn ℝ (Icc 0 1) P.hi := by
  refine ⟨convex_Icc _ _,?_⟩
  intro t ht u hu a b ha hb hab
  exact (P.combo ht hu (P.top ht) (P.top hu) ha hb hab).2

theorem concaveLo : ConcaveOn ℝ (Icc 0 1) P.lo := by
  refine ⟨convex_Icc _ _,?_⟩
  intro t ht u hu a b ha hb hab
  have h := (P.combo ht hu (P.bottom ht) (P.bottom hu) ha hb hab).1
  simp only [smul_eq_mul]
  linarith only [h]

end Strip

end Planar.KG
