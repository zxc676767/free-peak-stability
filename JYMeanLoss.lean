import JYMeanCut

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center TA
variable {v r : ℕ → ℝ}

/-- At the mean cutoff, the density term in the denominator vanishes identically. -/
theorem loss_identity (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TL.loss n s (aμ n s) * TL.F n s (aμ n s) = TS.cost n s (aμ n s) := by
  have h := (TF.lower_lift hn hs (mu_pos hn hs)).2.1
  have hm := mean0_eq hs
  unfold TS.mean0 at hm
  rw [hm,add_sub_cancel_left,sub_self,zero_mul,add_zero] at h
  rw [← TL.loss_eq hn hs (mem_insert_of_mem _ (aμ_mem hn hs)),
    ← TL.F_eq hn hs (mem_insert_of_mem _ (aμ_mem hn hs))]
  exact h

theorem sigma_tau (h : TS.Reg v) :
    Tendsto (fun n => Real.sqrt (sigma2 n (v n)) / tau n (v n)) atTop (𝓝 1) := by
  have hl := (variance_ratio h.zero h.grow).sqrt
  rw [Real.sqrt_one] at hl
  apply hl.congr'
  filter_upwards [h.good] with n hn
  rw [Real.sqrt_div' _ (scale_pos hn.1 hn.2).le]
  rfl

theorem loss_at_mean (h : TS.Reg v) :
    Tendsto (fun n => TL.loss n (v n) (aμ n (v n)) / Real.sqrt (sigma2 n (v n)))
      atTop (𝓝 (Real.sqrt (2/Real.pi))) := by
  have hh := (h.cuts tendsto_id (r:=fun n => aμ n (v n))
    (h.good.mono fun _ hn => aμ_mem hn.1 hn.2) (std_aμ h)).2
  simp only [id_eq,TG.G_zero,mul_one] at hh
  have hl := (hh.div (F_aμ h) (by norm_num)).div (sigma_tau h) one_ne_zero
  have he : TG.K⁻¹ / (1/2) / 1 = Real.sqrt (2 / Real.pi) := by
    have hp := TG.K_pos
    have he' : TG.K ^ 2 = 2 * Real.pi := by rw [TG.K_eq, Real.sq_sqrt (by positivity)]
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_one,div_pow,inv_pow,he']
    field_simp
    ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [h.good] with n hn
  have hp := TL.cdf_pos hn.1 hn.2 (aμ_mem hn.1 hn.2)
  simp only [Pi.div_apply]
  rw [← loss_identity hn.1 hn.2,div_right_comm,
    div_div_div_cancel_right₀ (tau_pos hn.1 hn.2).ne',div_right_comm,mul_div_cancel_right₀ _ hp.ne']

end Planar.JY
