import Z8IInts
open Set
namespace Planar.Z8I
open QC TG
set_option maxHeartbeats 900000
variable {n : ℕ} {a x y : ℝ} {j F : ℤ}

theorem K_inv : (39894:ℝ)/100000 ≤ K⁻¹ ∧ K⁻¹ ≤ (39895:ℝ)/100000 := by
  rw [←one_div,div_le_div_iff₀ (by norm_num) K_pos,div_le_div_iff₀ K_pos (by norm_num)]
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,K_eq,Real.sq_sqrt (by positivity)]
    linarith only [Real.pi_lt_d6]
  apply le_of_sq_le_sq _ (mul_pos (by norm_num) K_pos).le
  rw [mul_pow (39895:ℝ),K_eq,Real.sq_sqrt (by positivity)]
  linarith only [Real.pi_gt_d6]

theorem density_scale (hy : y ≤ H x - K/2)
    (hl : a-1/2 ≤ y*(39894/100000)) (hu : a-1/2 ≤ y*(39895/100000)) :
    a ≤ Phi x := by
  have h : a-1/2 ≤ y*K⁻¹ := by
    rcases le_total 0 y with hp|hp
    · exact hl.trans (mul_le_mul_of_nonneg_left K_inv.1 hp)
    exact hu.trans (mul_le_mul_of_nonpos_left K_inv.2 hp)
  have h' := h.trans (mul_le_mul_of_nonneg_right hy (inv_pos.mpr K_pos).le)
  rw [sub_mul,div_mul_eq_mul_div,mul_inv_cancel₀ K_pos.ne',← div_eq_mul_inv] at h'
  exact (sub_le_sub_iff_right _).mp h'

theorem scaled {c : ℤ} (h : (F-50000000)*(den n:ℤ) ≤ c*1000*num j n) :
    (F:ℝ)/10^8-1/2 ≤ primitive n ((j:ℝ)/4000)*((c:ℝ)/100000) := by
  have hh : ((F:ℝ)-50000000)*(den n:ℝ) ≤ (c:ℝ)*1000*(num j n:ℝ) := by exact_mod_cast h
  rw [num_cast] at hh
  apply le_of_mul_le_mul_right _ (den_pos n)
  linarith only [hh]

theorem phi_ok (h : phiOK j F = true) (hx : (j:ℝ)/4000 ≤ x) :
    (F:ℝ)/10^8 ≤ Phi x := by
  simp only [phiOK,Bool.and_eq_true,decide_eq_true_eq] at h
  apply le_trans _ (QS.Phi_inc.monotone hx)
  have he : primitive (order j) ((j:ℝ)/4000) ≤ H ((j:ℝ)/4000)-K/2 := by
    unfold order
    split
    · apply upper (by decide)
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show j < 0 by assumption).le) (by positivity)
    · apply lower (by decide)
      exact div_nonneg (by exact_mod_cast (not_lt.mp (show ¬ j < 0 by assumption))) (by positivity)
  apply density_scale he
  · simpa only [Int.cast_ofNat] using scaled (c:=39894) h.1
  simpa only [Int.cast_ofNat] using scaled (c:=39895) h.2

end Planar.Z8I