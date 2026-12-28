import NNChart

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

namespace Frame
variable (F : Frame (D i)) {l u : {j // j ≠ i} → ℝ}

theorem slab_mem {r : ℝ} {x : Space n} (he : ∀ j, j≠i → h j=w j) :
    (r,x) ∈ (F.e '' cell D w) \ (F.e '' cell D h) ↔
    r∈Ioc (h i) (w i) ∧ ∀ j : {j // j≠i}, F.rows j x ≤ h j-r*F.coef j := by
  have h₁ (g : ι → ℝ) : (r,x) ∈ F.e '' cell D g ↔ F.e.symm (r,x)∈cell D g := by
    constructor
    · rintro ⟨y,hy,hy'⟩
      rwa [←hy',F.e.symm_apply_apply]
    exact fun hu => ⟨_,hu,F.e.apply_symm_apply _⟩
  rw [mem_diff,h₁,h₁]
  constructor
  · rintro ⟨hw,hk⟩
    refine ⟨⟨?_,(F.eq_i _ _).symm.trans_le (hw i)⟩,?_⟩
    · by_contra! hn
      apply hk
      intro j
      by_cases hj : j=i
      · subst j; exact (F.eq_i _ _).trans_le hn
      rw [he _ hj]
      exact hw j
    intro j
    rw [le_sub_iff_add_le,←F.eq_j,he j j.2]
    exact hw j
  rintro ⟨hr,hx⟩
  constructor
  · intro j
    by_cases hj : j=i
    · subst j; exact (F.eq_i _ _).trans_le hr.2
    refine (F.eq_j ⟨j,hj⟩ _ _).trans_le ?_
    rw [←he _ hj]
    exact le_sub_iff_add_le.mp (hx ⟨j,hj⟩)
  exact fun h => (not_le.mpr hr.1) ((F.eq_i _ _).symm.trans_le (h i))

theorem slab_sub (he : ∀ j, j≠i → h j=w j)
    (hl : ∀ j, l j ≤ F.ht h j ∧ l j ≤ F.ht w j)
    (hu : ∀ j, F.ht h j ≤ u j ∧ F.ht w j ≤ u j) :
    Ioc (h i) (w i) ×ˢ cell F.rows l ⊆ (F.e '' cell D w) \ (F.e '' cell D h) ∧
    (F.e '' cell D w) \ (F.e '' cell D h) ⊆ Ioc (h i) (w i) ×ˢ cell F.rows u := by
  have hm (r : ℝ) (hr : r∈Ioc (h i) (w i)) (j : {j // j≠i}) :
      l j ≤ h j-r*F.coef j ∧ h j-r*F.coef j ≤ u j := by
    obtain ⟨h₁,h₂⟩ := hl j
    obtain ⟨h₃,h₄⟩ := hu j
    unfold ht at h₁ h₂ h₃ h₄
    rw [←he j j.2] at h₂ h₄
    rcases le_total 0 (F.coef j) with hc|hc
    · exact ⟨h₂.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr.2 hc) _),
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hr.1.le hc) _).trans h₃⟩
    exact ⟨h₁.trans (sub_le_sub_left (mul_le_mul_of_nonpos_right hr.1.le hc) _),
      (sub_le_sub_left (mul_le_mul_of_nonpos_right hr.2 hc) _).trans h₄⟩
  constructor
  · rintro ⟨r,x⟩ ⟨hr,hx⟩
    exact (F.slab_mem he).mpr ⟨hr,fun j => (hx j).trans (hm r hr j).1⟩
  rintro ⟨r,x⟩ hx
  obtain ⟨hr,hx⟩ := (F.slab_mem he).mp hx
  exact ⟨hr,fun j => (hx j).trans (hm r hr j).2⟩

end Frame

end Planar.NN
