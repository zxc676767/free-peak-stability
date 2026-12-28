import PRExact

/-! Relative to any fixed reference body, the translating vector is
unique at each positive level and affine in transformed time. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref
variable {n : ℕ} {s c x y t a b : ℝ} {f : Space n → ℝ} {J : Set ℝ}
variable {H K : Set (Space n)} {z w : Space n}

theorem translate_unique (h : Solid H) (ha : 0 ≤ a)
    (he : (fun p => z + a • p) '' H = (fun p => w + a • p) '' H) : z = w := by
  by_contra hn
  obtain ⟨g,hg⟩ := geometric_hahn_banach_point_point hn
  obtain ⟨p,hp,hp'⟩ := h.compact.exists_isMinOn h.nonempty g.continuous.continuousOn
  have hx : z + a • p ∈ (fun q => w + a • q) '' H := by
    rw [← he]
    exact mem_image_of_mem _ hp
  obtain ⟨q,hq,eq⟩ := hx
  have hh := congrArg g eq
  simp only [map_add,map_smul,smul_eq_mul] at hh
  exact (add_lt_add_of_lt_of_le hg
    (mul_le_mul_of_nonneg_left (show g p ≤ g q from hp' hq) ha)).ne hh.symm

theorem centered_body (ha : 0 < a)
    (he : (fun p => z + a • p) '' H = (fun p => w + a • p) '' K) :
    H = (fun p => a⁻¹ • (w-z) + p) '' K := by
  have hi : Function.Injective (fun v : Space n => z + a • v) := by
    intro p q heq
    exact smul_right_injective _ ha.ne' (add_left_cancel heq)
  apply (Set.image_injective.mpr hi)
  rw [he,image_image]
  simp only [smul_add,smul_inv_smul₀ ha.ne',← add_assoc,add_sub_cancel]

theorem AffineRange.moving (h : AffineRange s c f J) (hn : 0 < n) (hnj : J.Nonempty)
    (hk : Solid K) {u : ℝ → Space n}
    (he : ∀ t ∈ J, level f t = (fun p => u t + BP.high s c t • p) '' K) :
    ∃ z₀ z₁ : Space n, 0 ∈ (fun p => z₁ + p) '' K ∧ ∀ t ∈ J,
      u t = z₀ + T s t • z₁ ∧ level f t =
        (fun p => (z₀ - c • z₁) + BP.high s c t • (z₁ + p)) '' K := by
  obtain ⟨z,H,_,hz,hh⟩ := h.model hn hnj
  obtain ⟨x,hx⟩ := hnj
  let v := (BP.high s c x)⁻¹ • (u x - z)
  have e : H = (fun p => v + p) '' K := centered_body (h.radius x hx)
    ((hh _ hx).symm.trans (he _ hx))
  refine ⟨z + c • v,v,e ▸ hz,?_⟩
  intro t ht
  have ht' := hh t ht
  rw [e,image_image] at ht'
  refine ⟨?_,by rw [add_sub_cancel_right]; exact ht'⟩
  apply translate_unique hk (h.radius _ ht).le
  rw [← he t ht,ht']
  refine congrArg (fun p : Space n → Space n => p '' K) ?_
  ext p i
  simp [BP.high]
  ring

end Planar.PR
