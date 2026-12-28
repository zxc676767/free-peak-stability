import HPExpose

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
def point (θ m w : ι → ℝ) (i : ι) : Plane :=
  vertex θ m i - ∑ j, w j • vertex θ m j

def support (θ m w : ι → ℝ) (i : ι) : ℝ :=
  normal (θ i) (point θ m w i)

def body (θ m w : ι → ℝ) : Set Plane :=
  convexHull ℝ (range (point θ m w))

theorem body_compact (θ m w : ι → ℝ) : IsCompact (body θ m w) :=
  (finite_range _).isCompact_convexHull

theorem body_zero (θ m : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (0 : Plane) ∈ body θ m w := by
  have eq : ∑ i, w i • point θ m w i = 0 := by
    simp only [point,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw1,one_smul,sub_self]
  rw [← eq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hw1
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

theorem Angles.reaches (ht : Angles θ) (hm : ∀ i, 0 ≤ m i) (hc : ClosedChain θ m)
    (w : ι → ℝ) (i : ι) :
    IsGreatest ((normal (θ i)) '' body θ m w) (support θ m w i) := by
  refine ⟨⟨point θ m w i,subset_convexHull ℝ _ (mem_range_self i),rfl⟩,?_⟩
  have sub : body θ m w ⊆ {x | normal (θ i) x ≤ support θ m w i} := by
    apply convexHull_min _ (convex_halfSpace_le (normal (θ i)).isLinear _)
    rintro _ ⟨j,rfl⟩
    change normal (θ i) (point θ m w j) ≤ normal (θ i) (point θ m w i)
    unfold point
    rw [map_sub,map_sub]
    exact sub_le_sub (ht.expose hm hc i j) le_rfl
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

theorem Angles.nonneg (ht : Angles θ) (hm : ∀ i, 0 ≤ m i) (hc : ClosedChain θ m)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) : 0 ≤ support θ m w i :=
  (ht.reaches hm hc w i).2 ⟨0,body_zero θ m hw hw1,map_zero _⟩
end Planar.HP.Chain
