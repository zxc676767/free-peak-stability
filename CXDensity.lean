import CXArc
import CXKernel
import NDProfile
/-! From original Euclidean densities to their tilted distribution functions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Dimension ND Ref
variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

theorem info_meas (h : Law s f) : Measurable (information f) :=
  (measurable_const.div h.usc.measurable).log

theorem info_nn (h : Law s f) : ∀ᵐ x ∂sampling f, 0 ≤ information f x := by
  rw [sampling,ae_withDensity_iff h.usc.measurable.ennreal_ofReal]
  filter_upwards with x hx
  have hp : 0 < f x := by
    by_contra! h'
    exact hx (ENNReal.ofReal_eq_zero.mpr h')
  exact Real.log_nonneg ((one_le_div hp).mpr (h.M_eq.2 x))

theorem tilt_info (h : Law s f) (t : ℝ) :
    tilt (sampling f) (information f) t = M f * volume.real (level f t) := by
  rw [tilt,← integral_indicator (measurableSet_le (info_meas h) measurable_const),
     sampling,integral_withDensity_eq_integral_toReal_smul h.usc.measurable.ennreal_ofReal
       (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  trans ∫ x, (level f t).indicator (fun _ => M f) x
  · apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]
    by_cases hp : 0 < f x
    · have e : x ∈ level f t ↔ information f x ≤ t := h.level_iff.trans (and_iff_right hp)
      simp only [indicator,mem_setOf_eq,e]
      split
      · rw [information,Real.exp_log (div_pos h.M_eq.1 hp), mul_div_cancel₀ _ hp.ne']
      · rw [mul_zero]
    · rw [indicator_of_not_mem (show x ∉ level f t from fun hh => hp (h.level_iff.mp hh).1),
        le_antisymm (not_lt.mp hp) (h.nonneg x),zero_mul]
  · rw [integral_indicator_const _ (h.level_compact t).measurableSet,smul_eq_mul,mul_comm]

theorem rad_arc (h : Law s f) (hn : 0 < n) : Arc s (rad f) := by
  refine ⟨fun _ ht => Real.rpow_pos_of_pos (h.vol_pos ht) _,?_,
    fun _ _ hx hxy => h.ratio hn hx hxy,fun _ _ _ _ _ => h.mid hn⟩
  intro x hx y hy hxy
  apply Real.rpow_le_rpow measureReal_nonneg _ (by positivity)
  apply measureReal_mono _ (h.level_compact y).measure_lt_top.ne
  intro z hz
  exact h.level_iff.mpr ⟨(h.level_iff.mp hz).1,((h.level_iff.mp hz).2.trans hxy)⟩

theorem rroot {c : ℝ} (hc : 0 ≤ c) (hn : 0 < n) :
    (c^(1/(n:ℝ)))^n = c := by
  rw [one_div,Real.rpow_inv_natCast_pow hc hn.ne']

theorem info_arc (h : Law s f) (hn : 0 < n) :
    ∃ F, Arc s F ∧ ∀ t > 0, tilt (sampling f) (information f) t = (F t)^n := by
  refine ⟨_, (rad_arc h hn).mul (Real.rpow_pos_of_pos h.M_eq.1 (1/(n:ℝ))),?_⟩
  intro t ht
  rw [tilt_info h,mul_pow,rroot h.M_eq.1.le hn,rad,rroot (h.vol_pos ht).le hn]

end Planar.CX
