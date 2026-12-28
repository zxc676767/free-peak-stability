import TUContinuity
import TUDistance

/-! Continuity, vanishing at the open end and attainment of the sharp quotient. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem b_cont : ContinuousOn (b I n w) (insert 0 I) :=
  (continuousOn_const.mul h.plateau_cont).rpow_const (fun _ _ => Or.inr (by positivity))

theorem D_cont : ContinuousOn (fun a => D I n w (U I n w a)) (insert 0 I) := by
  refine (continuousOn_const (c:=(1:ℝ)) |>.sub (h.F_cont.comp h.b_cont ?_)).congr
    (fun _ ha => h.D_eq ha)
  exact fun a ha => (h.dom.pos _ (h.b_mem ha)).le

theorem quotient_cont : ContinuousOn (quotient I n w l) (insert 0 I) :=
  h.D_cont.div h.d_cont (fun _ ha => (h.d_pos ha).ne')

theorem quotient_pos (ha : a ∈ insert 0 I) : 0 < quotient I n w l a :=
  div_pos (h.D_pos ha) (h.d_pos ha)

theorem quotient_eq (ha : a ∈ insert 0 I) :
    quotient I n w l a = (1 - F I n w (b I n w a)) / d I n w l (U I n w a) := by
  rw [quotient,h.D_eq ha]

theorem quotient_tail (ha : a ∈ I) (hl : referenceMean I n w l < l a) :
    quotient I n w l a ≤ 1/(l a - referenceMean I n w l) := by
  have ha' := mem_insert_of_mem (0:ℝ) ha
  have hx := h.dom.pos _ ha
  have hy := h.dom.pos _ (h.b_mem ha')
  have h₀ := h.d_pos ha'
  have h₁ := h.clipped_lt ha
  have h₂ := h.F_mono (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) (h.lt_b ha').le
  rw [h.quotient_eq ha',div_le_div_iff₀ h₀ (sub_pos.mpr hl),one_mul]
  apply le_of_mul_le_mul_right _ h.J_pos
  calc
    _ ≤ (1 - F I n w a)*(l a-referenceMean I n w l)*J I n w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ 1)
        (sub_pos.mpr hl).le) h.J_pos.le
    _ = (l a-referenceMean I n w l)*(J I n w-mass I w (clip n a)) := by
      rw [F_clip _ _ _ hx,mul_comm (1-_),mul_assoc,sub_mul 1,one_mul,
        div_mul_cancel₀ _ h.J_pos.ne']
    _ ≤ _ := (h.d_lower ha).trans (mul_le_mul_of_nonneg_left h₁.le h₀.le)

theorem quotient_small (hl : ∀ C : ℝ, ∃ x ∈ I, C < l x) (hc : 0 < c) :
    ∃ x ∈ I, ∀ a ∈ I, x ≤ a → quotient I n w l a < c := by
  obtain ⟨x,hx,hc'⟩ := hl (referenceMean I n w l + 1/c)
  refine ⟨x,hx,fun a ha hxa => ?_⟩
  have he := hc'.trans_le (h.ls.monotoneOn hx ha hxa)
  have h₁ := one_div_pos.mpr hc
  have h₂ : referenceMean I n w l < l a := by linarith
  refine (h.quotient_tail ha h₂).trans_lt ?_
  rw [div_lt_iff₀ (sub_pos.mpr h₂),mul_comm]
  exact (div_lt_iff₀ hc).mp (by linarith)

theorem quotient_vanish (hl : ∀ C : ℝ, ∃ x ∈ I, C < l x) :
    Tendsto (fun t : I => quotient I n w l t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨x,hx,hq⟩ := h.quotient_small hl hε
  filter_upwards [eventually_ge_atTop (⟨x,hx⟩ : I)] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_pos (h.quotient_pos (mem_insert_of_mem 0 t.property))]
  exact hq _ t.property ht

theorem quotient_max (hl : ∀ C : ℝ, ∃ x ∈ I, C < l x) :
    ∃ a ∈ insert 0 I, ∀ x ∈ insert 0 I, quotient I n w l x ≤ quotient I n w l a := by
  have h₀ := h.quotient_pos (mem_insert (0:ℝ) I)
  obtain ⟨z,hz,hsmall⟩ := h.quotient_small hl h₀
  have hz' := h.dom.pos _ hz
  have hsub : Icc 0 z ⊆ insert 0 I := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · exact Or.inl e.symm
    exact Or.inr (h.dom.lower hz e hx.2)
  have h0 : (0:ℝ) ∈ Icc 0 z := ⟨le_rfl,hz'.le⟩
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ (h.quotient_cont.mono hsub)
  refine ⟨a,hsub ha,fun x hx => ?_⟩
  rcases le_or_gt x z with e|e
  · exact hmax (show x ∈ Icc 0 z from ⟨param_nn h.dom hx,e⟩)
  exact (hsmall _ ((mem_insert_iff.mp hx).resolve_left (hz'.trans e).ne') e.le).le.trans (hmax h0)

end Model

end Planar.TF

