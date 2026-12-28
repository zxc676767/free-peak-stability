import TUMaximum
import TFSeparate

/-! Explicit individual ratios, monotonicity of the crossing and a positive optimal value. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem b_strict : StrictMonoOn (b I n w) (insert 0 I) := by
  intro a ha c hc e
  rw [← h.T_strict.lt_iff_lt (h.b_mem ha) (h.b_mem hc),h.b_cross ha,h.b_cross hc]
  exact h.plateau_strict ha hc e

theorem U_ratio (ha : a ∈ I) (ht : t ∈ I) :
    U I n w a t / T I n w t = min 1 ((a/t)^n) / F I n w a := by
  have hj := h.J_pos
  have ha' := h.dom.pos _ ha
  have ht' := pow_pos (h.dom.pos _ ht) n
  have hm := h.mass_pos (mem_insert_of_mem (0:ℝ) ha)
  rw [U,T,clip,if_neg ha'.ne',F_clip _ _ _ ha',div_pow,
    show min 1 (a^n/t^n) = min (t^n) (a^n) / t^n by
      rw [← min_div_div_right ht'.le,div_self ht'.ne']]
  field_simp
  ring

theorem U_zero_ratio (ht : t ∈ I) (hw : (∫ x in I,w x) = 1) :
    U I n w 0 t / T I n w t = J I n w / t^n := by
  have hp := h.dom.pos _ ht
  simp [U,T,clip,mass,hw]

theorem d_F_lower (ha : a ∈ I) :
    (l a - referenceMean I n w l) * (1 - F I n w a) / F I n w a ≤
      d I n w l (U I n w a) := by
  rw [div_le_iff₀ (h.F_pos ha)]
  apply le_of_mul_le_mul_right _ h.J_pos
  rw [F_clip _ _ _ (h.dom.pos _ ha),mul_assoc,mul_assoc (d _ _ _ _ _),
    sub_mul 1,one_mul,div_mul_cancel₀ _ h.J_pos.ne']
  exact h.d_lower ha

theorem maximizing_value (hl : ∀ C : ℝ, ∃ x ∈ I, C < l x) :
    ∃ a ∈ insert 0 I, 0 < quotient I n w l a ∧
      quotient I n w l a = (1 - F I n w (b I n w a)) / d I n w l (U I n w a) ∧
      ∀ x ∈ insert 0 I, D I n w (U I n w x) ≤ quotient I n w l a * d I n w l (U I n w x) := by
  obtain ⟨a,ha,hm⟩ := h.quotient_max hl
  exact ⟨a,ha,h.quotient_pos ha,h.quotient_eq ha,fun x hx =>
    (div_le_iff₀ (h.d_pos hx)).mp (hm x hx)⟩

end Model

end Planar.TF

