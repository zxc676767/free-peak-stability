import Z8DReduction
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

def tail (μ : Measure Ω) (U : Ω → ℝ) (t : ℝ) := μ.real {x | t < U x}
def excess (μ : Measure Ω) (U : Ω → ℝ) (t : ℝ) := ∫ x, max (U x - t) 0 ∂μ
def mass (μ : Measure Ω) (U : Ω → ℝ) := ∫ x, max (U x) 0 ∂μ
def square (μ : Measure Ω) (U : Ω → ℝ) := ∫ x, (max (U x) 0)^2 ∂μ

theorem integral_tail (hi : Integrable U μ) (t : ℝ) :
    IntegrableOn (fun y => tail μ U (t+y)) I ∧
    (∫ y in I, tail μ U (t+y)) = excess μ U t := by
  let V := fun x => max (U x - t) 0
  have hj : Integrable V μ := (hi.sub (integrable_const _)).sup (integrable_const _)
  have hn : 0 ≤ᵐ[μ] V := Eventually.of_forall fun _ => le_max_right _ _
  have hm : Antitone (fun y => tail μ U (t+y)) := by
    intro y z hy
    exact measureReal_mono (fun _ hx => lt_of_le_of_lt (add_le_add le_rfl hy) hx)
  have he (y : ℝ) (hy : y ∈ I) : {x | y < V x} = {x | t+y < U x} := by
    ext x
    have h : ¬y < 0 := not_lt.mpr (le_of_lt hy)
    simp [V,lt_max_iff,h,lt_sub_iff_add_lt,add_comm y]
  constructor
  · refine ⟨hm.measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun y => (show 0 ≤ tail μ U (t+y) from measureReal_nonneg)))]
    refine lt_of_eq_of_lt ?_ hj.lintegral_lt_top
    rw [lintegral_eq_lintegral_meas_lt μ hn hj.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [he y hy]
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  change _ = ∫ x, V x ∂μ
  rw [hj.integral_eq_integral_meas_lt hn]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp only [he y hy,tail]

theorem mass_layer (hi : Integrable U μ) :
    IntegrableOn (tail μ U) I ∧ (∫ y in I, tail μ U y) = mass μ U := by
  simpa only [zero_add,mass,excess,sub_zero] using integral_tail hi 0

theorem mass_nonneg (μ : Measure Ω) (U : Ω → ℝ) : 0 ≤ mass μ U :=
  integral_nonneg fun _ => le_max_right _ _

theorem mass_pos (hi : Integrable U μ) (hp : 0 < tail μ U 0) : 0 < mass μ U := by
  apply (integral_pos_iff_support_of_nonneg (fun x => le_max_right (U x) 0)
    (hi.sup (integrable_const _))).mpr
  apply (ENNReal.toReal_pos_iff.mp hp).1.trans_le
  apply measure_mono
  intro x hx
  exact (lt_max_of_lt_left hx).ne'

end Planar.Z8G