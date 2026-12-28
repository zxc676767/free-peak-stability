import BCHSlice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


/-- Both signs give the same upper and lower bounds on the difference
quotient. No compactness or convexity of the inner base is needed. -/
theorem quotient (he : Jacobian e z) (hz : 0<z) (hA : IsCompact A) (hG : IsCompact G)
    (hu : ∀ x∈A, (e x).2∈G) (hl : ∀ v∈Icc (-a) a, ∀ u∈F, e.symm (v,u)∈A)
    (hb : b∈Icc (-a) a) (hb' : b≠0) :
    (mass e A b-mass e A 0)/b∈Icc (volume.real F/z) (volume.real G/z) := by
  rcases lt_or_gt_of_ne hb' with h|h
  · have hi : Ioc b 0 ⊆ Icc (-a) a := fun _ hv =>
      ⟨hb.1.trans hv.1.le,hv.2.trans (by linarith only [hb.1,h])⟩
    obtain ⟨h₁,h₂⟩ := increments he hA hG hu h.le (fun v hv => hl v (hi hv))
    constructor
    · rw [le_div_iff_of_neg h,div_mul_eq_mul_div,le_div_iff₀ hz]
      linarith only [h₁]
    rw [div_le_iff_of_neg h,div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [h₂]
  have hi : Ioc 0 b ⊆ Icc (-a) a := fun _ hv =>
    ⟨(neg_nonpos.mpr (h.le.trans hb.2)).trans hv.1.le,hv.2.trans hb.2⟩
  obtain ⟨h₁,h₂⟩ := increments he hA hG hu h.le (fun v hv => hl v (hi hv))
  constructor
  · rw [le_div_iff₀ h,div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [h₁]
  rw [div_le_iff₀ h,div_mul_eq_mul_div,le_div_iff₀ hz]
  linarith only [h₂]

theorem sandwich (he : Jacobian e z) (hz : 0<z) (hA : IsCompact A) (hG : IsCompact G)
    (hl : e.symm '' (Icc (-a) a ×ˢ F) ⊆ A)
    (hu : A ⊆ e.symm '' (Icc (-a) a ×ˢ G))
    (hb : b∈Icc (-a) a) :
    volume.real (A ∩ {x | (e x).1≤b}) - volume.real (A ∩ {x | (e x).1≤0}) ∈
      Icc (min (b*volume.real F/z) (b*volume.real G/z))
          (max (b*volume.real F/z) (b*volume.real G/z)) := by
  have h₁ : ∀ x∈A, (e x).2∈G := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hu hx
    rw [e.apply_symm_apply]
    exact hy.2
  have h₂ : ∀ v∈Icc (-a) a, ∀ u∈F, e.symm (v,u)∈A :=
    fun v hv u hu => hl ⟨(v,u),⟨hv,hu⟩,rfl⟩
  change mass e A b-mass e A 0∈_
  rcases lt_trichotomy b 0 with h|h|h
  · obtain ⟨hh,hi⟩ := quotient he hz hA hG h₁ h₂ hb h.ne
    rw [le_div_iff_of_neg h,div_mul_eq_mul_div,mul_comm (volume.real F)] at hh
    rw [div_le_iff_of_neg h,div_mul_eq_mul_div,mul_comm (volume.real G)] at hi
    exact ⟨(min_le_right _ _).trans hi,hh.trans (le_max_left _ _)⟩
  · simp [h]
  obtain ⟨hh,hi⟩ := quotient he hz hA hG h₁ h₂ hb h.ne'
  rw [le_div_iff₀ h,div_mul_eq_mul_div,mul_comm (volume.real F)] at hh
  rw [div_le_iff₀ h,div_mul_eq_mul_div,mul_comm (volume.real G)] at hi
  exact ⟨(min_le_left _ _).trans hh,hi.trans (le_max_right _ _)⟩

end Planar.BCH
