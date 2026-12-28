import OQConclusion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

theorem poly_scale (ha : ON.Polytope A) (ht : 0<t) : ON.Polytope (t • A) := by
  obtain ⟨ι,hι,L,h,rfl⟩ := ha
  refine ⟨ι,hι,L,fun i => t*h i,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    change L i (t • y)≤ t*h i
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy i) ht.le
  intro hx
  refine ⟨t⁻¹ • x,?_,smul_inv_smul₀ ht.ne' x⟩
  intro i
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ ht]
  exact hx i

theorem poly_segment (ha : ON.Polytope A) (hb : ON.Polytope B) (ht : t∈Ioo (0:ℝ) 1) :
    ON.Polytope (ON.segment A B t) :=
  (poly_scale ha (sub_pos.mpr ht.2)).add (poly_scale hb ht.1)

/-- For an arbitrary moving base, all three support bodies can be taken
polytopal while preserving strict accuracy bounds. -/
theorem poly_triple (hx : PR.Solid X) (hf : Good k f) (he : 0<ε)
    (h : ¬Moving X ξ k f E) :
    ∃ Y Z W, PR.Solid Y ∧ PR.Solid Z ∧ PR.Solid W ∧
      ON.Polytope Y ∧ ON.Polytope Z ∧ ON.Polytope W ∧
      ξ∈interior Y ∧ hausdorffDist X Y<ε ∧ error k Y Z W ξ 1 f<ε ∧ Q Y Z W<E := by
  unfold Moving at h
  push_neg at h
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨Y,Z,W,hy,hz,hw,hξ,hd,hl,hq⟩ := h ε he
  obtain ⟨A,ha,hA⟩ := sequence hy
  obtain ⟨B,hb,hB⟩ := sequence hz
  obtain ⟨C,hc',hC⟩ := sequence hw
  have h₁ := fun j => (ha j).1
  have h₂ := fun j => (hb j).1
  have h₃ := fun j => (hc' j).1
  have hv := (continuous_Q hy hz hw h₁ h₂ h₃ hA hB hC).eventually_lt_const (hq.trans hc)
  have hu := (loss_limit hy hz hw h₁ h₂ h₃ hA hB hC hξ hf 1).eventually_lt_const hl
  obtain ⟨j,hi,hj,hj',hj''⟩ :=
    ((centers hy hξ h₁ hA).and ((hA.move hy hx hd).and (hu.and hv))).exists
  exact ⟨A j,B j,C j,h₁ j,h₂ j,h₃ j,(ha j).2.1,(hb j).2.1,(hc' j).2.1,hi,hj,hj',hj''⟩

end Planar.OR
