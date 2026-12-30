import Z8DCubic
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8D
open TG QC
set_option maxHeartbeats 1600000
variable {p q a b r h u v C k m t y L : ℝ}


def spread (p q a b : ℝ) := 2*a^2/p+2*b^2/q-(a-b)^2

theorem spread_sq (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (a b : ℝ) :
    spread p q a b = (a-b)^2+2*(q*a+p*b)^2/(p*q) := by
  have he : q = 1-p := by linarith
  unfold spread
  field_simp
  rw [he]
  ring

theorem spread_cap (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : a ∈ Icc 0 (p^2)) (hb : b ∈ Icc 0 (q^2)) :
    spread p q a b ≤ p^2 + q^2 := by
  have h₁ : a^2 ≤ (p^2)^2 := pow_le_pow_left₀ ha.1 ha.2 2
  have h₂ : b^2 ≤ (q^2)^2 := pow_le_pow_left₀ hb.1 hb.2 2
  have h₃ : a*b ≤ p^2*q^2 := mul_le_mul ha.2 hb.2 hb.1 (sq_nonneg _)
  have h₄ : (2-p)*q*(a^2-(p^2)^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hq.le) (sub_nonpos.mpr h₁)
  have h₅ : (2-q)*p*(b^2-(q^2)^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hp.le) (sub_nonpos.mpr h₂)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (mul_pos hp hq).le
  have hd : spread p q (p^2) (q^2) = p^2 + q^2 := by
    unfold spread
    field_simp
    rw [show q=1-p by linarith]
    ring
  rw [←hd]
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  unfold spread
  field_simp
  linarith only [h₄,h₅,h₆]

theorem lift_positive (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : q*(L-p) ≤ a) (hb : 0 ≤ b) (hb' : b ≤ q^2)
    (hl : 1 < L) (hC : C^2 ≤ spread p q a b) (he : C*y = a-b) :
    1 ≤ y^2 * (1 + 2*q/p*(L/(L-1))^2) := by
  have hL := sub_pos.mpr hl
  have hpL : 0 < L-p := by linarith
  have hab : 0 < a-b := by
    linarith only [ha,hb',mul_pos hq hL,congrArg (· * q) hpq]
  have hC₀ : C ≠ 0 := by
    intro hx;rw [hx,zero_mul] at he;exact hab.ne he
  have hh : q*a+p*b ≤ q*(L/(L-1))*(a-b) := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left ha hq.le,
      mul_le_mul_of_nonneg_right hb' hpL.le,congrArg (· * (b*L)) hpq]
  rw [spread_sq hp hq hpq] at hC
  have ha' := le_trans (mul_pos hq hpL).le ha
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ q*a+p*b) hh 2
  have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
    (by norm_num : (0:ℝ) ≤ 2)) (mul_pos hp hq).le
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hC₀)
  rw [mul_one,←mul_assoc,←mul_pow,he]
  apply hC.trans
  apply (add_le_add le_rfl hh').trans_eq
  field_simp
  ring

end Planar.Z8D