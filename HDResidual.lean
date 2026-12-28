import HDShift

/-! Exponential decay of the matched displacement and the sharp
single-term asymptotic for the upper correction. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.HD
open BP
variable {θ : ℝ} {b : ℕ → ℝ}

theorem r_zero (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.high 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => r n (b n)) atTop (𝓝 0) := by
  have hx : 1-θ ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have ht' := ((scale_zero hx).mul (stir_tail ht hp he)).mul_const
    (Real.exp (2*(2/θ)/(1-θ)))
  rw [zero_mul,zero_mul] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
  · filter_upwards [hp] with n ha
    exact (r_pos n ha).le
  filter_upwards [hp,he,eventually_gt_atTop 0] with n hc h hn
  obtain ⟨hd,hr,hb⟩ := high_residual ht hn hc h
  obtain ⟨hp₁,hp₂⟩ := powerShift_bounds hx.1 hn hr.le hd
  have hu : Real.exp (-r n (b n)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)
  rw [r_factor hx.1 hn hc hd]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (scale_pos hx.1 hn).le
    (div_pos (stir_pos hn) (H_pos n hc)).le)
  exact (mul_le_of_le_one_left (zero_le_one.trans hp₁) hu).trans
    (hp₂.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hx.1.le)))

theorem powerShift_one (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.high 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => powerShift (1-θ) n (b n)) atTop (𝓝 1) := by
  have ht' := (((r_zero ht hp he).const_mul 2).div_const (1-θ)).rexp
  rw [mul_zero,zero_div,Real.exp_zero] at ht'
  have h : ∀ᶠ n in atTop, 1 ≤ powerShift (1-θ) n (b n) ∧
      powerShift (1-θ) n (b n) ≤ Real.exp (2 * r n (b n) / (1-θ)) := by
    filter_upwards [hp,he,eventually_gt_atTop 0] with n hc h hn
    exact powerShift_bounds (sub_pos.mpr ht.2) hn (r_pos n hc).le (high_residual ht hn hc h).1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

theorem r_asymptotic (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.high 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => r n (b n) / scale (1-θ) n) atTop (𝓝 1) := by
  have hx := sub_pos.mpr ht.2
  have h := (stir_tail ht hp he).mul
    ((r_zero ht hp he).neg.rexp.mul (powerShift_one ht hp he))
  rw [neg_zero,Real.exp_zero,mul_one,mul_one] at h
  apply h.congr'
  filter_upwards [hp,he,eventually_gt_atTop 0] with n hc h hn
  have hf := r_factor hx hn hc (high_residual ht hn hc h).1
  rw [mul_assoc] at hf
  exact ((eq_div_iff (scale_pos hx hn).ne').mpr
    ((mul_comm _ _).trans hf.symm))

end Planar.HD
