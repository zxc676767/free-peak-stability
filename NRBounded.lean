import NRBase
import HBBox

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NR
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

def proj (i : Fin n) : Form n := EuclideanSpace.proj i

def grid (D : ℕ → Form n) (j : ℕ) : Finset (Form n) :=
  Finset.univ.image proj ∪ Finset.univ.image (fun i => -proj i) ∪ (Finset.range j).image D

def outer (α β : Form n → ℝ) (D : ℕ → Form n) (j : ℕ) (t : ℝ) :=
  {p : Space n | ∀ L∈grid D j, L p ≤ α L + β L*t}

variable {α β : Form n → ℝ} {D : ℕ → Form n} {j k : ℕ}

theorem grid_mono (D : ℕ → Form n) : Monotone (grid D) := by
  intro i j hij
  exact Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.image_subset_image (Finset.range_mono hij))

theorem outer_anti (α β : Form n → ℝ) (D : ℕ → Form n) (t : ℝ) :
    Antitone (fun j => outer α β D j t) :=
  fun _ _ hij _ hp L hL => hp L (grid_mono D hij hL)

theorem outer_planes (hn : ∀ L, 0≤β L) (α : Form n → ℝ) (D : ℕ → Form n) (j : ℕ) :
    Planes (outer α β D j) := by
  refine ⟨↥(grid D j),inferInstance,Subtype.val,fun L => α L.val,fun L => β L.val,
    fun L => hn L.val,?_⟩
  intro t
  ext p
  exact ⟨fun hp L => hp _ L.property,fun hp L hL => hp ⟨L,hL⟩⟩

theorem outer_compact (α β : Form n → ℝ) (D : ℕ → Form n) (j : ℕ) (t : ℝ) :
    IsCompact (outer α β D j t) := by
  let R := fun L => α L + β L*t
  have hc : IsClosed (outer α β D j t) := by
    have he : outer α β D j t = ⋂ L∈grid D j, {p : Space n | L p ≤ R L} := by
      ext p
      simp only [outer,R,mem_setOf_eq,mem_iInter]
    rw [he]
    exact isClosed_biInter fun L _ => isClosed_le L.continuous continuous_const
  apply (HB.rect_compact (n:=n) (fun i => -R (-proj i)) (fun i => R (proj i))).of_isClosed_subset hc
  intro p hp i
  have h₁ : (proj i)∈grid D j := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have h₂ : (-proj i)∈grid D j := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  exact ⟨neg_le.mp (hp _ h₂),hp _ h₁⟩

end Planar.NR
