import TPBase

/-! Lifting each level to its weighted indicator gives an integrable
function on the product, with the original density and its exponential
lift as the two marginals. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

open PR

def strip (f : Space n → ℝ) := layer (M f) f

theorem strip_eq (f : Space n → ℝ) (t : ℝ) :
    (fun x => strip f (t,x)) = (level f t).indicator (fun _ => M f * Real.exp (-t)) := by
  ext x
  simp [strip,layer,level,indicator]

theorem strip_nn (hf : Law s f) (t : ℝ) (x : Space n) : 0 ≤ strip f (t,x) := by
  unfold strip layer
  split
  · exact (mul_pos hf.M_eq.1 (Real.exp_pos _)).le
  exact le_rfl

theorem strip_horizontal (hf : Law s f) (t : ℝ) :
    Integrable (fun x => strip f (t,x)) ∧
      (∫ x, strip f (t,x)) = p (sampling f) (information f) t := by
  rw [strip_eq]
  refine ⟨(integrable_indicator_iff (hf.level_compact t).measurableSet).mpr
    (integrableOn_const.mpr (Or.inr (hf.level_compact t).measure_lt_top)),?_⟩
  rw [integral_indicator_const _ (hf.level_compact t).measurableSet,smul_eq_mul,p,tilt_info hf]
  ring

theorem strip_vertical (hf : Law s f) (x : Space n) :
    IntegrableOn (fun t => strip f (t,x)) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), strip f (t,x)) = f x := by
  refine ⟨?_,layer_at_point hf.M_eq.1 (hf.nonneg _) (hf.M_eq.2 _)⟩
  by_cases hx : 0 < f x
  · by_contra h
    exact hx.ne ((integral_undef h).symm.trans
      (layer_at_point hf.M_eq.1 (hf.nonneg x) (hf.M_eq.2 x)))
  have he : (fun t => strip f (t,x)) = fun _ => (0:ℝ) := by
    funext t
    exact if_neg (not_le.mpr ((not_lt.mp hx).trans_lt (mul_pos hf.M_eq.1 (Real.exp_pos _))))
  rw [he]
  exact integrable_zero _ _ _

theorem strip_prod (hf : Law s f) :
    Integrable (strip f) ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  letI := hf.sampling_prob
  have hk : Measurable (strip f) := by
    unfold strip layer
    exact Measurable.ite (measurableSet_le (by fun_prop) (hf.usc.measurable.comp measurable_snd))
      (by fun_prop) measurable_const
  apply (integrable_prod_iff hk.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun t => (strip_horizontal hf t).1,?_⟩
  apply (p_int (sampling f) (info_meas hf)).integrableOn.integrable.congr
  filter_upwards with t
  simp only [Real.norm_of_nonneg (strip_nn hf t _),(strip_horizontal hf t).2]

theorem strip_mono (hf : Law s f) (he : M f = M g)
    (hl : x ∈ level f t → x ∈ level g t) : strip f (t,x) ≤ strip g (t,x) := by
  by_cases hx : x ∈ level f t
  · simp only [level,mem_setOf_eq] at hx hl
    simp only [strip,layer]
    rw [if_pos hx,if_pos (hl hx),he]
  have hh := mul_pos hf.M_eq.1 (Real.exp_pos (-t))
  simp only [level,mem_setOf_eq] at hx
  simp only [strip,layer]
  rw [if_neg hx,← he]
  split
  · exact hh.le
  exact le_rfl

end Planar.TD
