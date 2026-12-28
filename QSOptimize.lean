import QSScale

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


open QC ND Dimension

theorem optimized {f : Space n → ℝ} (hn : 0 < n) (hf : Law 0 f)
    (hv : 0 < BL.variance f) (t : ℝ) :
    |cdf f t - Phi t| ≤ (QG.constant + 1/TG.K + 1 + (2+2/TG.K)) *
      (1/Real.sqrt (n:ℝ) + (1-BL.variance f/n)^((1:ℝ)/3)) := by
  let d := 1 - BL.variance f/n
  let r := d^((1:ℝ)/3)
  let u := 1/Real.sqrt (n:ℝ) + r
  let a := Real.sqrt (BL.variance f)/Real.sqrt (n:ℝ)
  have hn' : 0 < (n:ℝ) := by positivity
  have hv' := (raw hn hf (by norm_num : (0:ℝ) < 1) 0).1
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hn').mpr hv')
  have hd' : d ≤ 1 := sub_le_self _ (div_nonneg hv.le hn'.le)
  have hr : 0 ≤ r := Real.rpow_nonneg hd _
  have hr3 : r^3 = d := by
    unfold r
    rw [← Real.rpow_mul_natCast hd]
    norm_num
  have hur : r ≤ u := le_add_of_nonneg_left (by positivity)
  have hu : 0 < u := by unfold u; positivity
  have hd₁ : d ≤ u := by
    apply le_trans _ hur
    by_cases h : 1 ≤ r
    · exact hd'.trans h
    rw [← hr3]
    calc
      r^3 = r*r*r := by ring
      _ ≤ r := (mul_le_of_le_one_right (mul_nonneg hr hr) (not_le.mp h).le).trans
        (mul_le_of_le_one_right hr (not_le.mp h).le)
  have hd₂ : d/u^2 ≤ u := by
    rw [div_le_iff₀ (by positivity : 0 < u^2),← hr3,← pow_succ']
    exact pow_le_pow_left₀ hr hur _
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt hv')
  have ha₂ : 1-a^2 = d := by
    unfold a d
    rw [div_pow,Real.sq_sqrt hv.le,Real.sq_sqrt hn'.le]
  have hs := scale ha ha' t
  rw [ha₂] at hs
  have hk := TG.K_pos
  have h₁ : QG.constant/Real.sqrt (n:ℝ) ≤ QG.constant*u := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) QG.constant_pos.le
  have h₂ := hs.trans (mul_le_mul_of_nonneg_left hd₁ (by positivity))
  have h₃ := centered_error hn hf hv hu t
  change |cdf f t - Phi (a*t)| ≤ QG.constant/Real.sqrt (n:ℝ) + u/TG.K + d/u^2 at h₃
  refine (abs_sub_le _ (Phi (a*t)) _).trans ((add_le_add
    (h₃.trans (add_le_add (add_le_add_right h₁ _) hd₂)) h₂).trans_eq ?_)
  change _ = _ * u
  ring

end Planar.QS
