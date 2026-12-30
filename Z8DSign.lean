import Z8DNegative
import Z8DNormal
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


theorem split_negative (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : q*(L-p) ≤ a) (hb : b ≤ q^2) (hl : L = -Real.log q)
    (hu : 0 < u) (hC : 0 < C) (he : C*u = b-a) :
    C*u ≤ q*(1-L) ∧ 0 < L ∧ L < 1 ∧ p < 16/25 := by
  have hv : C*u ≤ q*(1-L) := by
    linarith only [ha,hb,he,congrArg (· * q) hpq]
  have hi : 0 < L := by
    rw [hl]
    exact neg_pos.mpr (Real.log_neg hq (by linarith))
  have hl' : L < 1 := sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos hC hu).trans_le hv) hq.le)
  have h1 : 9/25 < Real.exp (-1) := by
    rw [Real.exp_neg,inv_eq_one_div,lt_div_iff₀ (Real.exp_pos _)]
    have he' := Real.exp_bound (x:=1) (by norm_num) (by decide : 0 < 5)
    norm_num [Finset.sum_range_succ,Nat.factorial] at he'
    linarith only [(abs_le.mp he').2]
  have h2 : Real.exp (-1) < q := by
    rw [←Real.exp_log hq,Real.exp_lt_exp]
    linarith only [hl,hl']
  exact ⟨hv,hi,hl',by linarith only [h1,h2,hpq]⟩

theorem cantelli (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 < C)
    (hu : 0 ≤ u) (he : C*u = b-a) {β : ℝ} (hβ : 0 ≤ β)
    (hv : lowerSpread p q a b β ≤ C^2) : p*u^2 ≤ q := by
  have h₁ : p*(b-a)^2 ≤ q*lowerSpread p q a b β := by
    have hs : 0 ≤ b-a := by rw [←he]; exact mul_nonneg hC.le hu
    have h1 : (b-a)^2 ≤ b^2 := pow_le_pow_left₀ hs (sub_le_self b ha) 2
    have h2 : b^2*p/q ≤ lowerSpread p q a b β := by
      unfold lowerSpread
      apply le_add_of_nonneg_of_le (by positivity)
      apply div_le_div_of_nonneg_right _ hq.le
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
    rw [div_le_iff₀ hq] at h2
    linarith only [h2,mul_le_mul_of_nonneg_left h1 hp.le]
  rw [←he] at h₁
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hC)
  linarith only [h₁,mul_le_mul_of_nonneg_left hv hq.le]

theorem far_tail (hp : p ≤ 1/10) (hC : 0 ≤ C) (hu : 3 ≤ u)
    (hc : C*u ≤ 1) (hk : 0 ≤ k) (y : ℝ) :
    p + C*k/stretch k - Phi y < bound k := by
  have h1 : C ≤ 1/3 := by linarith only [hc,mul_le_mul_of_nonneg_left hu hC]
  have h2 := div_le_self (mul_nonneg hC hk) (stretch_one k)
  unfold bound
  linarith only [hp,h2,mul_le_mul_of_nonneg_right h1 hk,hk,(Phi_bounds y).1]

end Planar.Z8D