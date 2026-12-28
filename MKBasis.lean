import MKBary

/-! Identities and uniform bounds for the normalized generators at all compactified knot positions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {μ : Measure ℝ}

theorem left_mass_pos (h : System I 1 w η k) : 0 < ∫ t in I, w t := by
  rw [← transform_zero h.dom]
  exact transform_pos h.dom h.wc (unit_weight h) h.wp ⟨le_rfl,(last_pos h.dom).le⟩

theorem right_mass_pos (h : System I 1 w η k) : 0 < ∫ t in I, w t*t := by
  have hp := last_pos h.dom
  have he := transform_pos h.dom h.wc (unit_weight h) h.wp
    (show lastPoint I ∈ Icc 0 (lastPoint I) from ⟨hp.le,le_rfl⟩)
  rwa [transform_last h.dom,lt_div_iff₀ hp,zero_mul] at he

theorem mid_mass_pos (h : System I 1 w η k) (ha : a ∈ I) : 0 < H I w a := by
  have hp := squash_mem h.dom ha
  have he := transform_pos h.dom h.wc (unit_weight h) h.wp
    (show squash a ∈ Icc 0 (lastPoint I) from ⟨hp.1.le,hp.2.le⟩)
  rwa [transform_mid h.dom _ hp,unsquash_squash (h.dom.pos _ ha),lt_div_iff₀ hp.1,zero_mul] at he

theorem basis_zero (h : System I 1 w η k) (hx : x ∈ I) :
    (∫ t in I, w t) * basis I w x 0 = 1 := by
  rw [basis,project_zero (h.dom.pos _ hx),transform_zero h.dom,
    mul_div_cancel₀ _ (left_mass_pos h).ne']

theorem basis_last (h : System I 1 w η k) (hx : x ∈ I) :
    (∫ t in I, w t*t) * basis I w x (lastPoint I) = x := by
  rw [basis,project_last h.dom hx,transform_last h.dom,
    div_div_div_cancel_right₀ (last_pos h.dom).ne',mul_div_cancel₀ _ (right_mass_pos h).ne']

theorem basis_interior (h : System I 1 w η k) (hx : x ∈ I) (ha : a = 0 ∨ a ∈ I) :
    H I w a * basis I w x (squash a) = min x a := by
  rcases ha with rfl|ha
  · rw [H_origin h.dom,zero_mul,min_eq_right (h.dom.pos _ hx).le]
  have hp := squash_mem h.dom ha
  rw [basis,project_mid h.dom hp (h.dom.pos _ hx),transform_mid h.dom _ hp,
    unsquash_squash (h.dom.pos _ ha),div_div_div_cancel_right₀ hp.1.ne',
    mul_div_cancel₀ _ (mid_mass_pos h ha).ne']

theorem basis_bounded (h : System I 1 w η k) (hx : x ∈ I) :
    ∃ C : ℝ, ∀ a ∈ I, min x a / H I w a ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (basis_cont h hx)
  refine ⟨C,fun a ha => ?_⟩
  have hp := squash_mem h.dom ha
  rw [← basis_interior h hx (Or.inr ha),mul_div_cancel_left₀ _ (mid_mass_pos h ha).ne']
  exact hC (mem_image_of_mem _ (show squash a ∈ Icc 0 (lastPoint I) from ⟨hp.1.le,hp.2.le⟩))

end Planar.MT

