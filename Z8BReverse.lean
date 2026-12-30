import Z8BMajorant
import Z8BOutside
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open TG QC

variable {a : ℝ}
set_option maxHeartbeats 800000

open ND Dimension
variable {n : ℕ} {f : Space n → ℝ}

theorem Phi_one : QC.Phi 1 ≤ 0.85 := by
  rw [Phi,div_le_iff₀ K_pos]
  have h := H_upper zero_le_one
  norm_num [upperPoly,approx] at h
  linarith only [h,K_low]

theorem cdf_monotone (hf : Law 0 f) : Monotone (QC.cdf f) := by
  letI := hf.sampling_prob
  intro s t h
  exact measureReal_mono (fun _ hx => le_trans hx h)

theorem cantelli (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) :
    1/2 ≤ QC.cdf f 1 := by
  letI := hf.sampling_prob
  let s := Real.sqrt (BL.variance f)
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have he : s^2 = BL.variance f := Real.sq_sqrt hv.le
  let A := {x | standardized f x ≤ 1}
  have ha : MeasurableSet A := measurableSet_le
    (((CX.info_meas hf).sub measurable_const).div_const _) measurable_const
  obtain ⟨hi,h₂,_⟩ := hf.moments hn (by simp)
  have hg := Ref.square_center hi h₂ (BL.mean f - s)
  have hh := (Ref.square_center hi h₂ (BL.mean f)).2
  have eq : (∫ x, (information f x - (BL.mean f - s))^2 ∂sampling f) =
      2 * BL.variance f := by
    rw [hg.2]
    change BL.variance f = (∫ x, information f x ^ 2 ∂sampling f) -
      (2 * BL.mean f) * BL.mean f + BL.mean f^2 at hh
    change (∫ x, information f x ^ 2 ∂sampling f) -
      (2 * (BL.mean f - s)) * BL.mean f + (BL.mean f - s)^2 = _
    linarith only [he,hh]
  have hb : ∀ x, Aᶜ.indicator (fun _ => 4 * BL.variance f) x ≤
      (information f x - (BL.mean f-s))^2 := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_not_mem (show x ∉ Aᶜ from fun h => h hx)]
      exact sq_nonneg _
    rw [indicator_of_mem (show x ∈ Aᶜ from hx),←he]
    change ¬(information f x - BL.mean f)/s ≤ 1 at hx
    rw [div_le_iff₀ hs] at hx
    have ht : 2*s ≤ information f x - (BL.mean f-s) := by linarith only [hx]
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*s) ht 2]
  have h := integral_mono ((integrable_const _).indicator ha.compl) hg.1 hb
  rw [integral_indicator_const _ ha.compl,measureReal_compl ha,measureReal_univ_eq_one,
    smul_eq_mul,eq] at h
  change 1/2 ≤ (sampling f).real A
  apply le_of_mul_le_mul_right _ hv
  linarith only [h]

theorem reverse (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hu : Real.exp (-1) ≤ QC.cdf f 0) (t : ℝ) :
    QC.Phi t - QC.cdf f t ≤ 1/2 := by
  rcases le_total t 0 with h|h
  · have he := QS.Phi_inc.monotone h
    rw [JH.Phi_zero] at he
    exact (sub_le_self _ (cdf_bounds hf t).1).trans he
  rcases le_total t 1 with h₁|h₁
  · have hp : 0.35 ≤ Real.exp (-1) := by
      rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)]
      have he := Real.exp_bound (x:=1) (by norm_num) (by decide : 0 < 4)
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      linarith only [(abs_le.mp he).2]
    linarith only [QS.Phi_inc.monotone h₁,Phi_one,hp,hu,cdf_monotone hf h]
  linarith only [(Phi_bounds t).2,cantelli hn hf hv,cdf_monotone hf h₁]

end Planar.Z8B
