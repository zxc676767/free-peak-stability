import FSHSigns
import FSMin
import FSGBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

theorem small_line (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : (1+s)*l^2 ≤ 2) (y : ℝ) :
    base s l + slope s l*T s y ≤ T s l := by
  rcases le_or_gt s 0 with h|h
  · have he : slope s l = 0 := by rw [slope,if_pos hc,if_pos h]
    rw [base,he,sub_zero,zero_mul,add_zero,← FS.min_mean hs hl]
    have hu := integral_mono (FS.min_int hs l) (integrable_const (T s l) (μ:=CX.noise))
      (fun x => min_le_right (T s x) (T s l))
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using hu
  have hb : base s l + slope s l*(1/s) = T s l := by
    rw [base,slope,if_pos hc,if_neg (not_le.mpr h)]
    field_simp
    ring
  apply le_trans _ hb.le
  have ht : T s y ≤ 1/s := by
    rw [T,if_neg h.ne']
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) h.le
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht (slope_nn hs hl)) _

theorem crossing (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : (1+s)*l^2 ≤ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < 1-slope s l ∧
      base s l = (1-slope s l)*T s t ∧
      (1-slope s l)*Real.exp (-((1+s)*t)) =
        Real.exp (-((1+s)*l)) * Real.exp (FSG.G s l) := by
  rcases le_or_gt s 0 with h|h
  · have he : slope s l = 0 := by rw [slope,if_pos hc,if_pos h]
    have h₀ := base_nn hs hl
    have h₁ : s*base s l < 1 :=
      (mul_nonpos_of_nonpos_of_nonneg h h₀).trans_lt one_pos
    refine ⟨BP.time s (base s l),TD.time_nonneg h₀ h₁,?_,?_,?_⟩
    · rw [he,sub_zero];exact one_pos
    · rw [TD.transform_time h₀ h₁,he,sub_zero,one_mul]
    rw [he,sub_zero,one_mul,FSG.G,if_pos h,base,he,sub_zero,← Real.exp_add]
    congr 1
    ring
  let q := 1+s-s*Real.exp (-l)
  have hq : 1 ≤ q := by
    unfold q
    linarith only [mul_le_of_le_one_right h.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl))]
  have hp := one_pos.trans_le hq
  let t := Real.log q/s
  have he : Real.exp (-s*t) = q⁻¹ := by
    rw [neg_mul,Real.exp_neg,show s*t = Real.log q from mul_div_cancel₀ _ h.ne',Real.exp_log hp]
  have hk : 1-slope s l = Real.exp (-s*l)*q := slope_eq h hc
  refine ⟨t,div_nonneg (Real.log_nonneg hq) h.le,by rw [hk];positivity,?_,?_⟩
  · rw [hk,T,if_neg h.ne',he,base_eq h hc]
    field_simp
    unfold q
    ring
  rw [hk,product s t,he,FSG.G,if_neg (not_le.mpr h),product s l]
  change _ = _ * Real.exp (l-t)
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg l]
  field_simp
  ring

end Planar.FSH

