import Z8EMills
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC

theorem dPhi (t : ℝ) : HasDerivAt Phi (phi t) t :=
  (TG.H_deriv _).div_const _

theorem normal_scale (hb : 25/36 ≤ b) (hu : b ≤ 1) (ht : 0 ≤ t) :
    ((1-b)/2)*t*phi (6/5*t) ≤ Phi (t/Real.sqrt b)-Phi t ∧
    Phi (t/Real.sqrt b)-Phi t ≤ (36/55)*(1-b)*t*phi t := by
  have h₀ : 0 < b := by linarith
  have hr := Real.sqrt_pos.mpr h₀
  have he := Real.sq_sqrt h₀.le
  have hl : 5/6 ≤ Real.sqrt b :=
    (Real.le_sqrt (by norm_num) h₀.le).mpr (by linarith)
  have hh : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have ht' : t ≤ t/Real.sqrt b :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right ht hh)
  have hp : t/Real.sqrt b ≤ 6/5*t :=
    (div_le_iff₀ hr).mpr (by linarith only [mul_le_mul_of_nonneg_left hl ht])
  have h : (t/Real.sqrt b-t)*(Real.sqrt b*(1+Real.sqrt b)) = (1-b)*t := by
    calc
      _ = (1-(Real.sqrt b)^2)*t := by
        rw [←mul_assoc,sub_mul,div_mul_cancel₀ _ hr.ne']
        ring
      _ = _ := by rw [he]
  obtain ⟨u,hv,hq⟩ := TZ.mvt ht' (fun u _ => dPhi u)
  have hm : 0 ≤ u := ht.trans hv.1
  have hφ₁ : phi (6/5*t) ≤ phi u :=
    div_le_div_of_nonneg_right (TG.G_antitone hm (hm.trans (hv.2.trans hp))
      (hv.2.trans hp)) TG.K_pos.le
  have hφ₂ : phi u ≤ phi t :=
    div_le_div_of_nonneg_right (TG.G_antitone ht hm hv.1) TG.K_pos.le
  have hr₁ : Real.sqrt b*(1+Real.sqrt b) ≤ 2 := by nlinarith
  have hr₂ : 55/36 ≤ Real.sqrt b*(1+Real.sqrt b) := by nlinarith
  have hd := sub_nonneg.mpr ht'
  rw [hq,mul_comm (phi u)]
  exact ⟨mul_le_mul (by linarith only [h,mul_le_mul_of_nonneg_left hr₁ hd])
    hφ₁ (phi_pos _).le hd,mul_le_mul
    (by linarith only [h,mul_le_mul_of_nonneg_left hr₂ hd]) hφ₂
    (phi_pos _).le (by have := sub_nonneg.mpr hu; positivity)⟩

theorem negative_scale (hb : 25/36 ≤ b) (hu : b ≤ 1) (ht : 0 ≤ t) :
    Phi (-t)-Phi (-t/Real.sqrt b) ≤ (36/55)*(1-b)*t*phi t := by
  rw [neg_div]
  have he (x : ℝ) : Phi (-x) = 1-Phi x := by
    rw [Phi,Phi,TG.H_neg,sub_div,div_self TG.K_pos.ne']
  rw [he,he]
  linarith only [(normal_scale hb hu ht).2]

theorem negative_factor (hb : 25/36 ≤ b) (hu : b ≤ 1) (ht : 0 ≤ t)
    (h₁ : t ≤ 1/2 → x ≤ (1-b)*(Phi t*(1-t*mills t)))
    (h₂ : 1/2 < t → ∀ k : ℝ, 0 ≤ k → (∀ a ≥ t, mills t-mills a ≤ k*a) → x ≤ (1-b)*k) :
    x + Phi (-t) - Phi (-t/Real.sqrt b) ≤ factor (-t)*(1-b) := by
  have hd := sub_nonneg.mpr hu
  have hs := negative_scale hb hu ht
  rw [factor,abs_neg,abs_of_nonneg ht]
  split_ifs with h h'
  · linarith only [h₁ h,hs,mul_le_mul_of_nonneg_left (negative_small ht h) hd]
  · have hh := h₂ (lt_of_not_ge h) 0.27 (by norm_num) (fun a _ =>
      (sub_le_sub_right (mills_decr (lt_of_not_ge h).le) _).trans (half_linear a))
    linarith only [hs,hh,mul_le_mul_of_nonneg_left (scale_density ht) hd,hd]
  have hh := h₂ (lt_of_not_ge h) 0.16 (by norm_num) (fun a _ =>
      (sub_le_sub_right (mills_decr (lt_of_not_ge h').le) _).trans (one_linear a))
  linarith only [hs,hh,mul_le_mul_of_nonneg_left (scale_density ht) hd,hd]

end Planar.Z8E