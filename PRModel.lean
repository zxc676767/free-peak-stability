import PRSolid

/-! Changing the reference scale and moving the origin to the center of
a family of homothetic bodies. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension
variable {n : ℕ} {K S : Set (Space n)} {r t : ℝ}

theorem hom_comp (z : Space n) (r t : ℝ) (x : Space n) :
    hom z r (hom z t x) = hom z (r*t) x := by
  ext i
  simp [hom]
  ring

theorem dilate_comp (K : Set (Space n)) (z : Space n) (r t : ℝ) :
    dilate (dilate K z t) z r = dilate K z (r*t) := by
  simp only [dilate,image_image,hom_comp]

theorem dilate_one (K : Set (Space n)) (z : Space n) : dilate K z 1 = K := by
  simp [dilate,show hom z 1 = id by ext; simp [hom]]

theorem Solid.dilation (h : Solid K) (z : Space n) (hr : 0 < r) :
    Solid (dilate K z r) := by
  refine ⟨dilate_compact h.compact _ _,?_,?_⟩
  · rw [dilate,hom_eq]
    exact h.convex.affine_image _
  · change 0 < area _
    rw [area_dilate _ _ hr.le]
    exact mul_pos (pow_pos hr n) h.pos

theorem vol_translate (K : Set (Space n)) (z : Space n) :
    volume.real ((fun x => z + x) '' K) = volume.real K := by
  have he : ((fun x => z + x) '' K) = (fun x => -z + x) ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,neg_add_cancel_left] using hy
    intro hx
    exact ⟨_,hx,add_neg_cancel_left _ _⟩
  rw [he,Measure.real,measure_preimage_add]
  rfl

theorem Solid.translate (h : Solid K) (z : Space n) :
    Solid ((fun x => z + x) '' K) :=
  ⟨h.compact.image (continuous_const.add continuous_id),h.convex.translate _,
    by rw [vol_translate]; exact h.pos⟩

/-- Geometric realization with the common center at the origin of the
reference body. The origin need not be an interior point. -/
def Model (K : ℝ → Set (Space n)) (J : Set ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ z : Space n, ∃ H : Set (Space n), Solid H ∧ 0 ∈ H ∧
    ∀ t ∈ J, K t = (fun x => z + R t • x) '' H

theorem model_of_dilates {G : ℝ → Set (Space n)} {R : ℝ → ℝ} {J : Set ℝ}
    {z : Space n} (hk : Solid K) (hz : z ∈ K) (ht : 0 < t)
    (h : ∀ x ∈ J, G x = dilate K z (R x / t)) :
    Model G J R := by
  refine ⟨z,_,(hk.dilation z (inv_pos.mpr ht)).translate (-z),?_,?_⟩
  · refine ⟨_,⟨_,hz,rfl⟩,?_⟩
    rw [hom,← add_smul,add_sub_cancel,one_smul]
    exact neg_add_cancel z
  intro x hx
  rw [h x hx,div_eq_mul_inv,← dilate_comp,image_image]
  refine congrArg (fun p : Space n → Space n => p '' dilate K z t⁻¹) ?_
  funext v
  ext i
  simp [hom]
  ring

end Planar.PR
