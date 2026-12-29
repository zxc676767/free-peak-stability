import JMTransfer
import QFTune

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7D
open QP JH QC
variable {n : ℕ} {a b t L : ℝ}


theorem conditioned_mean (hn : 0 < n) (ha : 0 < cut n t) :
    (∫ z, U n z ∂below n t) = -hnDrop n t := by
  letI := below_prob hn ha
  unfold U
  rw [integral_div,integral_sub (below_sum_int hn ha) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,(finite_mean_var hn ha).1,
    hnDrop,QF.dropMean,← neg_div,neg_sub]

theorem drop_pos (hn : 0 < n) (ha : 0 < cut n t) : 0 < hnDrop n t :=
  div_pos (QF.dropMean_pos hn ha) (by positivity)

/-- The variance deficit pays for the mass removed at the truncation. -/
theorem tail_bound (hn : 0 < n) (ht : 0 ≤ t) :
    t^2 * (1-JH.F n (cut n t)) ≤ 1-wn n t := by
  have ha : 0 < cut n t := by unfold JH.cut; positivity
  let A := {x | S n x ≤ cut n t}
  have hm : MeasurableSet A := measurableSet_le (S_meas n) measurable_const
  have hu : (∫ x, U n x ∂raw n) = 0 := by
    unfold U
    rw [integral_div,integral_sub (S_int_raw hn) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul,S_mean hn,sub_self,zero_div]
  have he : (∫ x in A, U n x ∂raw n) = -hnDrop n t * JH.F n (cut n t) := by
    have hh := conditioned_mean hn ha
    rw [below,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      ← Measure.real,← JH.F,inv_mul_eq_div] at hh
    exact (div_eq_iff (below_mass hn ha).ne').mp hh
  have hc : (∫ x in Aᶜ, U n x ∂raw n) = hnDrop n t * JH.F n (cut n t) := by
    have hi := integral_add_compl hm (U_int_raw hn)
    rw [hu,he] at hi
    linarith
  have hl : t*(1-JH.F n (cut n t)) ≤ hnDrop n t * JH.F n (cut n t) := by
    have h : (∫ _ in Aᶜ, t ∂raw n) ≤ ∫ x in Aᶜ, U n x ∂raw n := by
      apply setIntegral_mono_on (integrable_const t).integrableOn
        (U_int_raw hn).integrableOn hm.compl
      intro x hx
      exact (lt_of_not_ge fun h => hx ((cut_iff hn t x).mp h)).le
    rw [hc,setIntegral_const,measureReal_compl hm,measureReal_univ_eq_one,smul_eq_mul,mul_comm] at h
    exact h
  have hh := drop_pos hn ha
  have hj : JH.F n (cut n t) ≤ 1 := measureReal_le_one
  have hk := hl.trans (mul_le_of_le_one_right hh.le hj)
  rw [wn_eq hn ha]
  nlinarith only [mul_le_mul_of_nonneg_left hk ht,
    mul_nonneg (show 0 ≤ 1/Real.sqrt n + hnDrop n t by positivity) hh.le]

end Planar.Z7D
