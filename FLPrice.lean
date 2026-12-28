import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

def pressure (f : Space n → ℝ) (t : ℝ) := ∫ x, max (f x-t) 0

theorem pressure_int (hf : Law s f) (ht : 0 ≤ t) :
    Integrable (fun x => max (f x-t) 0) := by
  apply hf.integrable.mono' ((hf.usc.measurable.sub measurable_const).max
    measurable_const).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ ht) (hf.nonneg _)

theorem pressure_peak (hf : Law s f) : pressure f (M f) = 0 := by
  unfold pressure
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    max_eq_right (sub_nonpos.mpr (hf.M_eq.2 x)))

theorem pressure_tv (hf : Law s f) (hg : Law s g) (ht : 0 ≤ t) :
    pressure f t - pressure g t ≤ BL.tv f g := by
  have h₁ := (pressure_int hf ht).sub (pressure_int hg ht)
  have h₂ : Integrable (fun x => f x-g x) := hf.integrable.sub hg.integrable
  have h₃ : (∫ x, max (f x-t) 0 - max (g x-t) 0) ≤
      ∫ x, (|f x - g x| + (f x - g x)) / 2 := by
    apply integral_mono h₁ ((h₂.abs.add h₂).div_const 2)
    intro x
    simp only [Pi.sub_apply, Pi.add_apply]
    rcases le_total (f x) (g x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_add_cancel,zero_div]
      exact sub_nonpos.mpr (max_le_max (sub_le_sub_right h _) le_rfl)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [show max (f x-t) 0 ≤ max (g x-t) 0 + (f x-g x) from
      max_le (by linarith only [le_max_left (g x-t) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr h))]
  rw [integral_sub (pressure_int hf ht) (pressure_int hg ht),
    integral_div,integral_add h₂.abs h₂,integral_sub hf.integrable hg.integrable,hf.mass,hg.mass,
    sub_self,add_zero] at h₃
  exact h₃

theorem pressure_support (hf : Law s f) (ht : 0 ≤ t) (d : ℝ) :
    pressure f (M f * Real.exp (-d)) +
      (M f * Real.exp (-d) - t) * volume.real (level f d) ≤ pressure f t := by
  let b := M f * Real.exp (-d)
  have hi := hf.level_compact d
  have ha : Integrable ((level f d).indicator (fun _ => b-t)) volume :=
    (integrable_indicator_iff hi.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hi.measure_lt_top))
  have hb := pressure_int hf (mul_pos hf.M_eq.1 (Real.exp_pos (-d))).le
  have he : (∫ x, (level f d).indicator (fun _ => b-t) x) =
      (M f * Real.exp (-d) - t) * volume.real (level f d) := by
    rw [integral_indicator_const _ hi.measurableSet,smul_eq_mul,mul_comm]
  rw [pressure,pressure,← he,← integral_add hb ha]
  apply integral_mono (hb.add ha) (pressure_int hf ht)
  intro x
  simp only [Pi.add_apply]
  by_cases hx : x ∈ level f d
  · change b ≤ f x at hx
    rw [indicator_of_mem (show x ∈ level f d from hx),max_eq_left (sub_nonneg.mpr hx)]
    exact le_trans (by unfold b; linarith : _ ≤ f x - t) (le_max_left _ _)
  have hx' : ¬ M f * Real.exp (-d) ≤ f x := hx
  rw [indicator_of_not_mem hx,add_zero,max_eq_right (sub_nonpos.mpr (le_of_not_ge hx'))]
  exact le_max_right _ _

end Planar.FL

