import OCFamily
import LPContact

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PH
open Dimension NP NJ LP KL.Plane ND JS
variable {K X₀ P J : Set (Space 2)} {e : KG.E ≃L[ℝ] Space 2}
  {z : Space 2} {s u v p g k c a d : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ} {w : Ω → ℝ}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2}
  {U : Dual 2 → ℝ} {A L : ℝ → ℝ}

/-- The geometric constraints before choosing the quantile parameter. -/
structure Pair (K P J : Set (Space 2)) (p g k : ℝ) : Prop where
  left : LH.Body P
  right : LH.Body J
  mass : mixed K P = p
  split : P+J = (p+g) • K
  cost : mixed J P ≤ (p+k)*mixed J K

theorem Pair.summand (h : Pair K P J p g k) (hk : LH.Body K) (hr : 0 ≤ p+g) :
    LH.Summand K P (p+g) := LH.summand_of_eq hk h.left h.right hr h.split

theorem Pair.length (h : Pair K P J p g k) (hk : LH.Body K) (hv : volume.real K = 1)
    (hr : 0 ≤ p+g) : LH.length K P ≤ min p (Real.sqrt (g*k)) :=
  LH.sharp_length hk h.left h.right hv h.mass hr h.split h.cost

theorem Pair.test (h : Pair K P J (A c) (L (-c)) (A (-c))) (hc : c∈Ioo (-1:ℝ) 1) :
    LX.Test K P J A L c := ⟨hc,h.left,h.right,h.mass,h.split,h.cost⟩

theorem center_move (X₀ : Set (Space 2)) (z : Space 2) : center X₀ z = move z X₀ := by
  rw [center_eq,move]
  simp only [sub_eq_add_neg,add_comm (-z)]

theorem move_left (K P : Set (Space 2)) (z : Space 2) :
    mixed (move z K) P = mixed K P := by
  rw [LH.symm,move_mixed,LH.symm]

private theorem shift_split {R : ℝ} (h : P+J = R • center X₀ z) :
    P + move (-(R • z)) J = R • X₀ := by
  have he : P + move (-(R • z)) J = move (-(R • z)) (P+J) := by
    ext w
    constructor
    · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,Set.add_mem_add hx hy,by simp only [add_sub_assoc]⟩
    rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y- -(R • z),⟨y,hy,rfl⟩,by simp only [add_sub_assoc]⟩
  rw [he,h,center_move]
  ext w
  constructor
  · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    exact ⟨y,hy,by simp only [smul_sub,sub_neg_eq_add,sub_add_cancel]⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨R • (y-z),⟨y-z,⟨y,hy,rfl⟩,rfl⟩,by simp only [smul_sub,sub_neg_eq_add,sub_add_cancel]⟩

/-- Translate only the complementary body. This keeps the original test and
its associated surface integral unchanged even when z lies on the boundary. -/
theorem Pair.unshift (h : Pair (center X₀ z) P J p g k) :
    Pair X₀ P (move (-((p+g) • z)) J) p g k := by
  refine ⟨h.left,move_body h.right _,?_,shift_split h.split,?_⟩
  · simpa only [center_move,move_left] using h.mass
  rw [move_left,move_left]
  simpa only [center_move,move_mixed] using h.cost

end Planar.PH
