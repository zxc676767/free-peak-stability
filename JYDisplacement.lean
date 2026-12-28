import JYShift

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center
theorem T_twelve (h : s ≤ 1/12) : 6 ≤ T s 12 := by
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · rw [T,if_neg hs.ne,le_div_iff_of_neg hs]
    linarith [Real.add_one_le_exp (-s*12)]
  · norm_num [T]
  rw [T,if_neg hs.ne',le_div_iff₀ hs]
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*12)) (Real.exp_pos (-s*12)).le
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at h₁
  rw [neg_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s*12+1)
  nlinarith only [h₁,mul_nonneg hs.le (sub_nonneg.mpr h)]

theorem dilation_le (hn : 0 < n) (ha : 1/4 ≤ a) :
    a ^ (-(1/(n:ℝ))) ≤ 1+3/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < a := by linarith
  apply le_of_not_gt
  intro h
  have h₁ := pow_lt_pow_left₀ h (by positivity) hn.ne'
  rw [Real.rpow_neg hp.le,inv_pow,one_div,Real.rpow_inv_natCast_pow hp.le hn.ne'] at h₁
  have h₂ := one_add_mul_le_pow (by linarith [show 0 < 3/(n:ℝ) by positivity] :
    (-2:ℝ) ≤ 3/(n:ℝ)) n
  rw [mul_div_cancel₀ _ hn'.ne'] at h₂
  have h₃ := h₂.trans_lt h₁
  rw [lt_inv_comm₀ (by norm_num) hp] at h₃
  norm_num at h₃
  linarith

theorem displacement (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : s ≤ 1/12) (hF : 1/4 ≤ TL.F n s (T s (mu n s))) :
    BP.time s (TL.b n s (T s (mu n s))) - mu n s ∈ Icc (0:ℝ) 12 := by
  letI := U_prob hn hs
  let a := T s (mu n s)
  have ha : a ∈ BP.interval s := MT.T_mem _ (mu_pos hn hs)
  have hb := TL.b_mem hn hs (mem_insert_of_mem _ ha)
  have hp := TL.cdf_pos hn hs ha
  have hu : TL.F n s a ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  change BP.time s (TL.b n s a) - mu n s ∈ _
  have hlo : 1 ≤ TL.F n s a ^ (-(1/(n:ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (by simp [show (0:ℝ) ≤ n from by positivity])
  constructor
  · rw [sub_nonneg,← (T_strict s).le_iff_le,T_time hb,TL.b,if_neg ha.1.ne']
    exact le_mul_of_one_le_right ha.1.le hlo
  rw [sub_le_iff_le_add',time_le hb,T_add,TL.b,if_neg ha.1.ne']
  refine (mul_le_mul_of_nonneg_left (dilation_le hn hF) ha.1.le).trans ?_
  rw [mul_add,mul_one]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right (Q_bound hs) (by positivity)).trans ?_
  rw [mul_right_comm,mul_comm _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (T_twelve h)) (Real.exp_pos _).le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

end Planar.JY
