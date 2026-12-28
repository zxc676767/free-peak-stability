import JSMix

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LN
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ} {x y : Space n}

structure Potential (A B : Set (Space n)) (f g : Space n → ℝ) : Prop where
  first : Continuous f
  second : Continuous g
  convex : ConvexOn ℝ A f
  feasible : ∀ x ∈ A, ∀ y ∈ B, ⟪x,y⟫ ≤ f x + g y
  cover : ∀ U V : Set (Space n), (∀ x ∈ A, ∀ y ∈ B, f x + g y = ⟪x,y⟫ →
    x ∈ U ∨ y ∈ V) → (1:ℝ≥0∞) ≤ volume U + volume V

theorem Potential.support (h : Potential A B f g) (_hx : x ∈ A) (hy : y ∈ B)
    (he : f x + g y = ⟪x,y⟫) (z : Space n) (hz : z ∈ A) :
    f x + ⟪z-x,y⟫ ≤ f z := by
  rw [inner_sub_left]
  linarith only [he,h.feasible z hz y hy]

theorem Potential.image_le (h : Potential A B f g) {X Y : Space n → Space n}
    (hs : ∀ m, X m + Y m = (2:ℝ) • m)
    (ht : ∀ x ∈ A, ∀ y ∈ B, f x + g y = ⟪x,y⟫ → X ((1/2:ℝ) • (x+y)) = x)
    (S : Set (Space n)) :
    (1:ℝ≥0∞) ≤ volume (X '' S) + volume (Y '' (JS.mix A B (1/2) \ S)) := by
  apply h.cover
  intro x hx y hy he
  let m := (1/2:ℝ) • (x+y)
  have hm : m ∈ JS.mix A B (1/2) := by
    unfold JS.mix m
    rw [smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
  have h₁ : X m = x := ht x hx y hy he
  have h₂ : Y m = y := by
    have h₀ := hs m
    rw [h₁,show (2:ℝ) • m = x+y by unfold m;rw [smul_smul];norm_num] at h₀
    exact add_left_cancel h₀
  by_cases hv : m ∈ S
  · exact Or.inl ⟨m,hv,h₁⟩
  exact Or.inr ⟨m,⟨hm,hv⟩,h₂⟩

end Planar.LN

