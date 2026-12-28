import BPChange
import CXDensity
import PRPeakLevel
import PRCorrespondence
import Mathlib.MeasureTheory.Function.EssSup

/-! Essential peak, weak superlevels, and the full mode set including zero-volume plateaux. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open ND Dimension
variable {f : Space n → ℝ}

theorem above_pos (h : Law s f) (ha : a < M f) : 0 < volume {x | a < f x} := by
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt ha h.M_eq.1)
  have hu₀ := (le_max_right _ _).trans_lt hu
  have hua := (le_max_left _ _).trans_lt hu
  let y := Real.log (M f / u)
  have hy : 0 < y := Real.log_pos ((one_lt_div hu₀).mpr hu')
  have he : M f * Real.exp (-y) = u := by
    rw [Real.exp_neg,show y = Real.log _ from rfl,Real.exp_log (div_pos h.M_eq.1 hu₀),inv_div,
      mul_div_cancel₀ _ h.M_eq.1.ne']
  have hp : 0 < volume (level f y) := by
    have hv := h.vol_pos hy
    by_contra! he'
    simp [Measure.real,nonpos_iff_eq_zero.mp he'] at hv
  refine hp.trans_le (measure_mono ?_)
  intro x hx
  exact hua.trans_le (he ▸ (show M f * Real.exp (-y) ≤ f x from hx))

theorem peak_essential (h : Law s f) : essSup f volume = M f := by
  rw [essSup_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_,fun _ ha => le_of_not_gt fun ht => (above_pos h ht).ne' ha⟩
  change volume {x | M f < f x} = 0
  rw [show {x | M f < f x} = ∅ by ext x; simp [not_lt.mpr (h.M_eq.2 x)],measure_empty]

def K (s : ℝ) (f : Space n → ℝ) (t : ℝ) := level f (time s t)

theorem K_eq (s : ℝ) (f : Space n → ℝ) (t : ℝ) :
    K s f t = {x | M f * psi s t ≤ f x} := rfl

theorem K_T (s : ℝ) (f : Space n → ℝ) (y : ℝ) :
    K s f (T s y) = level f y := by rw [K,time_T]

theorem K_iff (h : Law s f) {t : ℝ} (ht : s*t < 1) {w : Space n} :
    w ∈ K s f t ↔ 0 < f w ∧ T s (information f w) ≤ t := by
  have he : T s (time s t) = t := by
    by_cases hs : s = 0
    · simp [T,time,hs]
    rw [time,if_neg hs,T,if_neg hs,mul_div_assoc',neg_mul_neg, mul_div_cancel_left₀ _ hs,
      Real.exp_log (sub_pos.mpr ht),sub_sub_cancel,mul_div_cancel_left₀ _ hs]
  rw [K,h.level_iff,← (T_strict s).le_iff_le,he]
  rfl

theorem K_zero (h : Law s f) : K s f 0 = {w | f w = M f} := by
  rw [← T_zero s,K_T]
  ext w
  simp only [level,neg_zero,Real.exp_zero,mul_one,mem_setOf_eq]
  exact ⟨fun hw => le_antisymm (h.M_eq.2 w) hw,fun hw => hw.ge⟩

theorem mode_intersection (h : Law s f) :
    {w | f w = M f} = ⋂ t ∈ interval s, K s f t := by
  rw [← K_zero h,← T_zero s,K_T]
  ext w
  rw [PR.mem_zero h,mem_iInter₂]
  refine ⟨fun hw t ht => hw _ (PR.time_pos ht),fun hw y hy => ?_⟩
  rw [← K_T s]
  exact hw _ (PR.time_mem s hy)

end Planar.BP

