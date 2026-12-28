import FSHHinge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

open FSH CX
variable {l : ℝ}

/-- Retaining the minimum in this bound keeps the inequality strict even
when approaching the cutoff from the right. -/
theorem far_strong (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : ¬(1+s)*l^2 ≤ 2) :
    error s l ≤ Real.exp (-((1+s)*l))*((1-Real.exp (-((1+s)*l)))/(1+s)) := by
  rw [error,absolute (bent_int hs l) (line_int hs l) (balance hs hl).symm]
  have he : FSH.slope s l = 1-Real.exp (-((1+s)*l)) := if_neg hc
  have hb : FSH.base s l = 0 := by rw [FSH.base,he,sub_self,zero_div]
  have hi : Integrable (fun y => max (bent s l y - line s l y) 0) noise :=
    ((bent_int hs l).sub (line_int hs l)).sup (integrable_const 0)
  refine le_trans (integral_mono_ae hi ((bent_int hs l).const_mul (Real.exp (-((1+s)*l)))) ?_) ?_
  · filter_upwards [noise_nonneg] with y hy
    have hp (y : ℝ) (hy : 0 ≤ y) : 0 ≤ T s y := by
      simpa only [T_zero] using (T_strict s).monotone hy
    have hn : 0 ≤ 1-Real.exp (-((1+s)*l)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hl)))
    rw [line,hb,he,zero_add]
    exact max_le (by unfold bent; linarith only [
      mul_le_mul_of_nonneg_left (min_le_left (T s y) (T s l)) hn])
      (mul_nonneg (Real.exp_pos _).le (le_min (hp y hy) (hp l hl)))
  rw [integral_const_mul]
  unfold bent
  rw [min_mean hs hl]

theorem far_uniform (hs : 0 < 1+s) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : ℝ, 0 ≤ l → ¬(1+s)*l^2 ≤ 2 →
      error s l ≤ (1-r)*(Real.exp (-((1+s)*l))*l^2)/2 := by
  let r := min (1/2) (Real.exp (-(4+(1+s))))
  have hr : 0 < r := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨r,hr,?_⟩
  intro l hl hc
  have hn : r ≤ 1/2 := min_le_left _ _
  apply (far_strong hs hl hc).trans
  rw [show (1-r)*(Real.exp (-((1+s)*l))*l^2)/2 =
    Real.exp (-((1+s)*l))*((1-r)*l^2/2) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [div_le_div_iff₀ hs (by norm_num)]
  by_cases hh : (1+s)*l^2 ≤ 4
  · have hkl : (1+s)*l ≤ 4+(1+s) := by
      rcases le_total l 1 with h|h
      · linarith only [mul_le_mul_of_nonneg_left h hs.le]
      linarith only [hh,mul_le_mul_of_nonneg_left (by nlinarith : l ≤ l^2) hs.le,hs]
    have hw : r ≤ Real.exp (-((1+s)*l)) :=
      (min_le_right _ _).trans (Real.exp_le_exp.mpr (neg_le_neg hkl))
    linarith only [hw,mul_le_mul_of_nonneg_left (not_le.mp hc).le (by linarith : 0 ≤ 1-r)]
  linarith only [Real.exp_pos (-((1+s)*l)),hn,
    mul_le_mul_of_nonneg_left (not_le.mp hh).le (by linarith : 0 ≤ 1-r)]

end Planar.FS
