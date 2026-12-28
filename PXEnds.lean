import PXWall

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

variable {e₀ : KG.E ≃L[ℝ] Space 2}

theorem end_prices (hX : LH.Body X) (hx : x∈X) (hP : LH.Body (segment ℝ a b))
    (hs : M.surface e₀ (move x X)) (hw : Weight μ w R) (hp : M.test e₀ w (segment ℝ a b))
    (hc : ∀ᵐ ω ∂μ, 0<M.obs (e₀ ⁻¹' move x X) ω → w ω ≤ k)
    (he : MeasurePreserving e volume volume) (he' : e (0,d)=b-a) (hd : 0<d)
    (S : KG.Profile (e ⁻¹' X)) :
    (S.left < (e.symm x).1 → d ≤ k * size S 0) ∧
    ((e.symm x).1 < S.left+S.width → d ≤ k * size S 1) := by
  have hh (u : KG.E) (hu : u∈e ⁻¹' X) :
      d * max (u.1-(e.symm x).1) 0 - d * min (u.1-(e.symm x).1) 0 ≤
      k * (size S 1 * max (u.1-(e.symm x).1) 0 - size S 0 * min (u.1-(e.symm x).1) 0) := by
    have hz : u-e.symm x ∈ e ⁻¹' move x X := by
      rw [mem_preimage,map_sub,e.apply_symm_apply]
      exact ⟨e u,hu,rfl⟩
    have h := wall_contact hX hx hP hs hw hp hc he a hz
    rwa [vertical_pre hd he',wall_profile S,wall_vertical hd.le,Prod.fst_sub] at h
  constructor
  · intro hl
    have hh' := hh _ S.first
    have hneg := sub_neg.mpr hl
    simp only [max_eq_right hneg.le,min_eq_left hneg.le,mul_zero,zero_sub,mul_neg,
      ← mul_assoc] at hh'
    apply le_of_mul_le_mul_right _ (neg_pos.mpr hneg)
    rwa [mul_neg,mul_neg]
  intro hr
  have hh' := hh _ S.last
  have hpos := sub_pos.mpr hr
  simp only [max_eq_left hpos.le,min_eq_right hpos.le,mul_zero,sub_zero,← mul_assoc] at hh'
  exact le_of_mul_le_mul_right hh' hpos

end Planar.PX
