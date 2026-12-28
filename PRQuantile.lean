import PRCumulative
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The inverse of the projected cumulative volume, continuous on the
closed mass range and differentiable at every interior mass. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.PR
open ND Dimension
variable {n : ℕ} {K L S : Set (Split n)} {x y t a b c : ℝ}

def quant (K : Set (Split n)) (c : ℝ) := by
  classical
  exact if h : ∃ x ∈ Icc (left K) (right K), cum K x = c then h.choose else left K

theorem Body.quant_spec (h : Body K) (hc : c ∈ Icc 0 (volume.real K)) :
    quant K c ∈ Icc (left K) (right K) ∧ cum K (quant K c) = c := by
  rw [quant,dif_pos (h.cut hc)]
  exact (h.cut hc).choose_spec

theorem Body.quant_zero (h : Body K) : quant K 0 = left K := by
  obtain ⟨hl,he⟩ := h.quant_spec (left_mem_Icc.mpr h.pos.le)
  exact h.cum_strict.injOn hl (left_mem_Icc.mpr (sub_pos.mp h.width_pos).le)
    (he.trans h.cum_left.symm)

theorem Body.quant_inner (h : Body K) (hc : c ∈ Ioo 0 (volume.real K)) :
    quant K c ∈ Ioo (left K) (right K) := by
  obtain ⟨ht,he⟩ := h.quant_spec (Ioo_subset_Icc_self hc)
  refine ⟨lt_of_not_ge fun hl => ?_,lt_of_not_ge fun hr => ?_⟩
  · exact not_le.mpr hc.1 (he.symm.trans_le ((h.cum_mono hl).trans_eq h.cum_left))
  · exact not_le.mpr hc.2 (h.cum_right.symm.trans_le ((h.cum_mono hr).trans_eq he))

theorem Body.quant_cont (h : Body K) : ContinuousOn (quant K) (Icc 0 (volume.real K)) := by
  intro c hc
  obtain ⟨ht,he⟩ := h.quant_spec hc
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hl : x < left K
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hl.trans_le (h.quant_spec hu).1.1
    have hh : cum K x < c :=
      (h.cum_strict ⟨le_of_not_gt hl,hx.le.trans ht.2⟩ ht hx).trans_eq he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh)]
      with u hu hu'
    exact lt_of_not_ge fun hle => not_le.mpr (show cum K x < u from hu')
      ((h.quant_spec hu).2.symm.trans_le (h.cum_mono hle))
  · intro x hx
    by_cases hr : right K < x
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (h.quant_spec hu).1.2.trans_lt hr
    have hh : c < cum K x :=
      he.symm.trans_lt (h.cum_strict ht ⟨ht.1.trans hx.le,le_of_not_gt hr⟩ hx)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
      with u hu hu'
    exact lt_of_not_ge fun hle => not_le.mpr (show u < cum K x from hu')
      ((h.cum_mono hle).trans_eq (h.quant_spec hu).2)

theorem Body.quant_deriv (h : Body K) (hc : c ∈ Ioo 0 (volume.real K)) :
    HasDerivAt (quant K) ((height K (quant K c))⁻¹) c := by
  have hI := Icc_mem_nhds hc.1 hc.2
  apply HasDerivAt.of_local_left_inverse (h.quant_cont.continuousAt hI)
    (h.cum_deriv (h.quant_inner hc)) (h.height_pos (h.quant_inner hc)).ne'
  filter_upwards [hI] with u hu
  exact (h.quant_spec hu).2

end Planar.PR