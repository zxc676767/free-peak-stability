import Z8ATilt
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


variable {α x z : ℝ}

def wt (f : Space n → ℝ) (α : ℝ) (u : Space n) :=
  f u * Real.exp (α * QC.standardized f u)

def wd (f : Space n → ℝ) (α t : ℝ) (u : QP.Vec n) :=
  (level f (t*Real.sqrt (BL.variance f)+BL.mean f)).indicator (wt f α) ((JZ.coords n).symm u)

theorem wd_box (h : Law 0 f) (hv : 0 < BL.variance f) (ha : 0 < α) (t : ℝ) :
    PL.Box (wd f α t) := by
  let D := level f (t*Real.sqrt (BL.variance f)+BL.mean f)
  have hc : IsCompact D := h.level_compact _
  have hw : Measurable (wt f α) := h.usc.measurable.mul (measurable_const.mul (std_meas h)).exp
  refine ⟨(hw.indicator hc.measurableSet).comp (JZ.coords n).symm.measurable,
    fun _ => indicator_nonneg (fun x _ => mul_nonneg (h.nonneg x) (Real.exp_pos _).le) _,
    (JZ.coords n) '' D,M f * Real.exp (α*t),hc.image (JZ.coord_cont _),
    mul_nonneg h.M_eq.1.le (Real.exp_pos _).le,?_⟩
  intro u
  by_cases hu : (JZ.coords n).symm u ∈ D
  · have hy : u ∈ (JZ.coords n) '' D := ⟨_,hu,(JZ.coords n).apply_symm_apply _⟩
    rw [wd,indicator_of_mem hu,indicator_of_mem hy]
    have hx : QC.standardized f ((JZ.coords n).symm u) ≤ t := by
      rw [QC.standardized,div_le_iff₀ (Real.sqrt_pos.mpr hv),sub_le_iff_le_add]
      exact (h.level_iff.mp hu).2
    exact mul_le_mul (h.M_eq.2 _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha.le))
      (Real.exp_pos _).le h.M_eq.1.le
  · rw [wd,indicator_of_not_mem hu]
    exact indicator_nonneg (fun _ _ => mul_nonneg h.M_eq.1.le (Real.exp_pos _).le) _

theorem wd_mass (h : Law 0 f) (hv : 0 < BL.variance f) (ha : 0 < α) (t : ℝ) :
    tilt (sampling f) (fun x => α*QC.standardized f x) (α*t) = ∫ x, wd f α t x := by
  have he : {x | α*QC.standardized f x ≤ α*t} = {x | QC.standardized f x ≤ t} := by
    ext; simp [mul_le_mul_iff_of_pos_left ha]
  have hvv : MeasurePreserving (JZ.coords n) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  rw [tilt,he,← integral_indicator (measurableSet_le (std_meas h) measurable_const),
    sampling,integral_withDensity_eq_integral_toReal_smul h.usc.measurable.ennreal_ofReal
       (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← hvv.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,wd,MeasurableEquiv.symm_apply_apply,
    ENNReal.toReal_ofReal (h.nonneg x),smul_eq_mul]
  by_cases hp : 0 < f x
  · simp only [indicator,mem_setOf_eq,QC.standardized,h.level_iff,
      div_le_iff₀ (Real.sqrt_pos.mpr hv),sub_le_iff_le_add,
      and_iff_right (show x ∈ positive f from hp),wt]
    split <;> simp
  · have hz := le_antisymm (not_lt.mp hp) (h.nonneg x)
    rw [indicator_of_not_mem (show x ∉ level f _ from fun hh => hp (h.level_iff.mp hh).1),
        hz,zero_mul]

theorem log_wt (h : Law 0 f) (α : ℝ) (u : Space n) (hu : 0 < f u) :
    Real.log (wt f α u) = (1 - α/Real.sqrt (BL.variance f))*Real.log (f u)
      + (α/Real.sqrt (BL.variance f))*(Real.log (M f)-BL.mean f) := by
  rw [wt,Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_exp,QC.standardized,information,
      Real.log_div h.M_eq.1.ne' hu.ne']
  ring

end Planar.Z8A