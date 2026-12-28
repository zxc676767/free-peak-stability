import TFCross
import TUF

/-! The crossing point, strict inequality a < b(a) and overlap of the two normalized profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

def b (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (a : ℝ) :=
  (J I n w * plateau I n w a)^((n:ℝ)⁻¹)

namespace Model
variable (h : Model I n w l)
include h

theorem b_pow (ha : a ∈ insert 0 I) :
    b I n w a ^ n = J I n w * plateau I n w a :=
  Real.rpow_inv_natCast_pow (mul_pos h.J_pos (h.plateau_pos ha)).le h.dim.ne'

theorem b_mem (ha : a ∈ insert 0 I) : b I n w a ∈ I := by
  obtain ⟨x,hx,e⟩ := h.cross ha
  rw [b,← e,T,mul_div_cancel₀ _ h.J_pos.ne',
    Real.pow_rpow_inv_natCast (h.dom.pos _ hx).le h.dim.ne']
  exact hx

theorem b_cross (ha : a ∈ insert 0 I) :
    T I n w (b I n w a) = plateau I n w a := by
  rw [T,h.b_pow ha,mul_div_cancel_left₀ _ h.J_pos.ne']

theorem lt_b (ha : a ∈ insert 0 I) : a < b I n w a := by
  rcases mem_insert_iff.mp ha with rfl|hi
  · exact h.dom.pos _ (h.b_mem ha)
  have h₁ := (h.left_side hi hi le_rfl).2
  rw [← h.b_cross ha] at h₁
  exact (h.T_strict.lt_iff_lt hi (h.b_mem ha)).mp h₁

theorem b_eq (ha : a ∈ I) :
    b I n w a = a * (F I n w a)^(-(1/(n:ℝ))) := by
  have ha' := h.dom.pos _ ha
  have he := h.F_pos ha
  have hp := h.mass_pos (mem_insert_of_mem (0:ℝ) ha)
  have hj := h.J_pos
  have eq : J I n w * plateau I n w a = a^n * (F I n w a)⁻¹ := by
    rw [plateau,cap,if_neg ha'.ne',F_clip _ _ _ ha']
    field_simp
    ring
  rw [b,eq,Real.mul_rpow (pow_nonneg ha'.le n) (inv_nonneg.mpr he.le),
    Real.pow_rpow_inv_natCast ha'.le h.dim.ne',Real.inv_rpow he.le,
    one_div,Real.rpow_neg he.le]

omit h in
theorem b_zero (n : ℕ) (hw : (∫ t in I, w t) = 1) :
    b I n w 0 = (J I n w)^((n:ℝ)⁻¹) := by
  simp [b,plateau,mass,cap,clip,hw]

theorem overlap (ha : a ∈ insert 0 I) (ht : t ∈ I) :
    min (T I n w t) (U I n w a t) =
      min (t^n) (b I n w a ^ n) / J I n w := by
  have hp := h.J_pos
  rw [h.b_pow ha,← min_div_div_right hp.le,mul_div_cancel_left₀ _ hp.ne']
  rcases le_or_gt a t with h'|h'
  · rw [h.plateau_eq ha ht h']; rfl
  obtain ⟨h₁,h₂⟩ := h.left_side ((mem_insert_iff.mp ha).resolve_left
     ((h.dom.pos t ht).trans h').ne') ht h'.le
  exact (min_eq_left h₁.le).trans (min_eq_left h₂.le).symm

end Model

end Planar.TF

