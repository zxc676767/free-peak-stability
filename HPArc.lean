import HPPlaneArea

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
/-- Cyclically ordered normals, allowing arbitrarily many edges. -/
structure Angles (θ : ι → ℝ) : Prop where
  order : StrictMono θ
  period : ∀ i j, θ i - θ j < 2*π

def turn (θ : ι → ℝ) (i k : ι) := θ k - θ i + if k < i then 2*π else 0

theorem Angles.bounds (ht : Angles θ) (i k : ι) :
    0 ≤ turn θ i k ∧ turn θ i k ≤ 2*π := by
  unfold turn
  split
  · rename_i h
    constructor <;> linarith [ht.period i k, ht.order h]
  · rename_i h
    constructor <;> linarith [ht.period k i, ht.order.monotone (le_of_not_gt h)]

theorem Angles.arc (ht : Angles θ) (i j k : ι) :
    turn θ i k < turn θ i j ↔
      if j < i then k < j ∨ i ≤ k else k < j ∧ i ≤ k := by
  unfold turn
  have hk := ht.order.lt_iff_lt (a := k) (b := j)
  have h₁ := ht.period j k
  have h₂ := ht.period k j
  by_cases u : k < i
  · by_cases v : j < i
    · simp [u,v,not_le.mpr u,hk]
    · simp only [if_pos u,if_neg v,not_le.mpr u,and_false,iff_false]
      linarith
  · by_cases v : j < i
    · simp only [if_neg u,if_pos v,le_of_not_gt u,or_true,iff_true]
      linarith
    · simp [u,v,le_of_not_gt u,hk]

abbrev Plane := ℝ × ℝ

def normal (t : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun z := Real.cos t * z.1 + Real.sin t * z.2
  map_add' z y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' r z := by simp [smul_eq_mul]; ring

def edge (θ m : ι → ℝ) (k : ι) : Plane :=
  m k • (-Real.sin (θ k),Real.cos (θ k))

theorem edge_normal (θ m : ι → ℝ) (i k : ι) :
    normal (θ i) (edge θ m k) = -(m k * Real.sin (turn θ i k)) := by
  unfold turn
  split <;> simp [normal,edge,Real.sin_sub,Real.sin_add_two_pi] <;> ring

theorem Angles.after (ht : Angles θ) (hm : ∀ k, 0 ≤ m k) (i k : ι)
    (h : turn θ i k ≤ π) : normal (θ i) (edge θ m k) ≤ 0 := by
  rw [edge_normal]
  exact neg_nonpos.mpr (mul_nonneg (hm k) (Real.sin_nonneg_of_nonneg_of_le_pi
    (ht.bounds i k).1 h))

theorem Angles.before (ht : Angles θ) (hm : ∀ k, 0 ≤ m k) (i k : ι)
    (h : π ≤ turn θ i k) : 0 ≤ normal (θ i) (edge θ m k) := by
  rw [edge_normal]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
    (show turn θ i k - π ≤ π by linarith [(ht.bounds i k).2])
  rw [Real.sin_sub_pi] at hs
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hm k) (neg_nonneg.mp hs))
end Planar.HP.Chain
