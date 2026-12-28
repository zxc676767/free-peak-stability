import QGHeight
import TCWeight
import TLCrossValue

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QG
variable {n : ℕ} {a b x y z t : ℝ}


theorem center_density (hn : 0 < n) :
    TS.P n 0 (TS.center n 0) = TS.height n 0 / Real.sqrt (n:ℝ) := by
  rw [TS.height,tau_eq,mul_div_cancel_right₀ _ (by positivity : Real.sqrt (n:ℝ) ≠ 0)]

theorem shape_zero (hn : 0 < n) (hx : (n:ℝ) + Real.sqrt (n:ℝ)*x ≤ 0) :
    TS.shape n 0 x = 0 := by
  have h := TS.scaled_P hn (s:=0) (by simp) x
  have h' : TS.P n 0 (TS.center n 0) ≠ 0 := by
    rw [center_density hn]
    exact (div_pos (height_pos hn) (by positivity)).ne'
  apply (mul_eq_zero.mp _).resolve_left h'
  rw [← h,center_eq,tau_eq,indicator_of_not_mem (show _ ∉ Ioi (0:ℝ) from not_lt.mpr hx)]

theorem cdf_formula (hn : 0 < n) (t : ℝ) :
    TL.F n 0 ((n:ℝ) + Real.sqrt (n:ℝ)*t) =
      TS.height n 0 * (∫ x in Iic t, TS.shape n 0 x) +
      TS.height n 0 / Real.sqrt (n:ℝ) * TS.shape n 0 t := by
  let z := (n:ℝ) + Real.sqrt (n:ℝ)*t
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  change TL.F n 0 z = _
  rcases lt_or_ge 0 z with hz|hz
  · have hi : z ∈ BP.interval 0 := ⟨hz,by simp⟩
    have he : TS.std n 0 z = t := by
      simp [TS.std,tau_eq,center_eq,BP.time,z,hp.ne']
    have hc := TS.scaled_P hn hs t
    rw [center_density hn,center_eq,tau_eq,
      indicator_of_mem (show z ∈ Ioi (0:ℝ) from hz)] at hc
    rw [← hc,← TL.F_eq hn hs (mem_insert_of_mem _ hi),← he]
    rw [← TS.head_eq hn hs hi]
    simpa only [Ref.T,if_true,TS.P,TS.head] using (TF.lower_lift hn hs hz).1
  have he : TL.F n 0 z = 0 := by
    have h : TL.F n 0 z ≤ TL.F n 0 0 := by
      letI : IsProbabilityMeasure (BP.U_law n 0) := by
        rw [← BP.U_law_eq hn hs]
        exact isProbabilityMeasure_map ((Ref.T_continuous 0).measurable.comp
          (Center.W_measurable n 0)).aemeasurable
      exact measureReal_mono (Iic_subset_Iic.mpr hz)
    rw [TL.F_zero] at h
    exact le_antisymm h measureReal_nonneg
  have hi : (∫ x in Iic t, TS.shape n 0 x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact shape_zero hn ((add_le_add_left
      (mul_le_mul_of_nonneg_left (mem_Iic.mp hx) hp.le) _).trans hz)
  rw [he,hi,shape_zero hn hz,mul_zero,mul_zero,add_zero]

end Planar.QG
