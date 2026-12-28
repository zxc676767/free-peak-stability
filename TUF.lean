import TFModels
import TUBase

/-! Continuity and monotonicity of the integrated cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

theorem Model.F_integrable (h : Model I n w l) (ha : 0 ≤ a) :
    IntegrableOn (fun t => min (t^n) (a^n) * w t) I := by
  refine h.pow_int.mono' ((((continuous_id.pow n).min continuous_const).continuousOn.mul
    h.wc).aestronglyMeasurable h.dom.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  have hp := h.wp _ ht
  have hq := h.dom.pos _ ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ min (t ^ n) (a ^ n) * w t)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le

theorem Model.F_cont (h : Model I n w l) : ContinuousOn (F I n w) (Ici 0) := by
  unfold F mass
  apply ContinuousOn.div_const
  apply continuousOn_of_dominated (bound:=fun t => t^n * w t)
  · exact fun _ ha => (h.F_integrable ha).aestronglyMeasurable
  · intro a ha
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    have hp := h.wp _ ht
    have hq := h.dom.pos _ ht
    have ha' : 0 ≤ a := ha
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ min (t ^ n) (a ^ n) * w t)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
  · exact h.pow_int
  · filter_upwards with t
    exact ((continuous_const.min (continuous_id.pow n)).mul continuous_const).continuousOn

theorem Model.F_mono (h : Model I n w l) : MonotoneOn (F I n w) (Ici 0) := by
  intro x hx y hy hxy
  refine div_le_div_of_nonneg_right
    (integral_mono_ae (h.F_integrable hx) (h.F_integrable hy) ?_) h.J_pos.le
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (pow_le_pow_left₀ hx hxy n))
    (h.wp _ ht).le

theorem Model.F_pos (h : Model I n w l) (ha : a ∈ I) : 0 < F I n w a := by
  rw [F_clip _ _ _ (h.dom.pos _ ha)]
  exact div_pos (h.mass_pos (mem_insert_of_mem _ ha)) h.J_pos

end Planar.TF

