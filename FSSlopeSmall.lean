import FSHSigns

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

variable {l : ℝ}

def wedge (s l : ℝ) := T s l - T (1+s) l

theorem wedge_eq (hs : 0 < 1+s) (l : ℝ) :
    wedge s l = T s l - (1-Real.exp (-((1+s)*l)))/(1+s) := by
  unfold wedge
  rw [show T (1+s) l = _ from if_neg hs.ne',neg_mul]

theorem wedge_deriv (s l : ℝ) :
    HasDerivAt (wedge s) (Real.exp (-s*l) - Real.exp (-((1+s)*l))) l := by
  rw [← neg_mul (1+s)]
  exact (T_deriv s l).sub (T_deriv (1+s) l)

theorem wedge_upper (hp : 0 < s) (hl : 0 ≤ l) : wedge s l ≤ l^2/2 := by
  let f (t : ℝ) := t^2/2-wedge s t
  have hd (t : ℝ) : HasDerivAt f (t - (Real.exp (-s*t)-Real.exp (-((1+s)*t)))) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).sub (wedge_deriv s t) using 1
    norm_num
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have h₁ : Real.exp (-s*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) ht')
    have h₂ : 0 ≤ 1-Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'))
    rw [(hd t).deriv,FSH.product]
    linarith only [mul_le_mul_of_nonneg_right h₁ h₂,Real.add_one_le_exp (-t)]
  have he := hm left_mem_Ici hl hl
  rw [show f 0 = 0 by simp [f,wedge,T_zero]] at he
  exact sub_nonneg.mp he

theorem slope_wedge (hs : 0 < 1+s) (hc : (1+s)*l^2 ≤ 2) :
    FSH.slope s l = max s 0 * (1+s) * wedge s l := by
  rw [FSH.slope,if_pos hc,wedge_eq hs l]
  rcases le_total s 0 with h|h
  · rw [if_pos h,max_eq_right h,zero_mul,zero_mul]
  rw [max_eq_left h]
  split_ifs with h'
  · rw [le_antisymm h' h,zero_mul,zero_mul]
  field_simp
  ring

theorem slope_small (hs : 0 < 1+s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, 0 ≤ l → (1+s)*l^2 ≤ 2 → FSH.slope s l ≤ C*l^2 := by
  refine ⟨max s 0 * (1+s)/2,by positivity,?_⟩
  intro l hl hc
  rw [slope_wedge hs hc]
  rcases le_or_gt s 0 with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h.le]
  linarith only [mul_le_mul_of_nonneg_left (wedge_upper h hl) (mul_nonneg h.le hs.le)]

end Planar.FS
