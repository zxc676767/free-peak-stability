import FSHHinge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

open FSH CX
variable {η : ℝ}

/-- A compact upper envelope for the scaled logarithmic loss. -/
theorem envelope_uniform (he : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, η ≤ z → z^2 ≤ 2 →
      Real.exp (z-1+Real.exp (-z)) - 1 ≤ (1-r)*z^2/2 := by
  let u := min η 1
  have hu : 0 < u := lt_min he one_pos
  let v := Real.sqrt 2
  have hv : v^2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hv' : 1 ≤ v := by nlinarith only [hv,Real.sqrt_nonneg 2]
  have hne : (Icc u v).Nonempty := nonempty_Icc.mpr ((min_le_right η 1).trans hv')
  let F (z : ℝ) := (Real.exp (z-1+Real.exp (-z))-1)/(z^2/2)
  have hp (z : ℝ) (hz : z ∈ Icc u v) : 0 < z := hu.trans_le hz.1
  have hc : ContinuousOn F (Icc u v) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro z hz
    have := hp z hz
    positivity
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hx' := hp x hx
  have he' := Real.exp_lt_exp.mpr (FSG.logbound_strict hx'
    (by nlinarith only [hv,hx.2,hx']))
  rw [Real.exp_log (by positivity)] at he'
  have hlt : F x < 1 := by
    unfold F
    rw [div_lt_iff₀ (by positivity)]
    linarith only [he']
  refine ⟨1-F x,sub_pos.mpr hlt,?_⟩
  intro z hz hz'
  have hz₀ := he.trans_le hz
  have hzx : F z ≤ F x := hmax (show z ∈ Icc u v from
    ⟨(min_le_left _ _).trans hz,by nlinarith only [hv,hv',hz']⟩)
  unfold F at hzx
  rw [sub_sub_cancel, mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < z^2/2)).mp hzx

theorem near_uniform (hs : 0 < 1+s) (he : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : ℝ, η ≤ l → (1+s)*l^2 ≤ 2 →
      error s l ≤ (1-r)*(Real.exp (-((1+s)*l))*l^2)/2 := by
  have hroot := Real.sqrt_pos.mpr hs
  obtain ⟨r,hr,hr'⟩ := envelope_uniform (mul_pos hroot he)
  refine ⟨r,hr,?_⟩
  intro l hl hc
  have hl₀ := (he.trans_le hl).le
  rw [near_eq hs hl₀ hc]
  have heq : (Real.sqrt (1+s)*l)^2 = (1+s)*l^2 := by rw [mul_pow,Real.sq_sqrt hs.le]
  have hhh := hr' _ (mul_le_mul_of_nonneg_left hl hroot.le) (heq.le.trans hc)
  rw [heq] at hhh
  have hp : Real.exp (FSG.G s l)-1 ≤ (1-r)*((1+s)*l^2)/2 := by
    linarith only [hhh,Real.exp_le_exp.mpr (FSG.G_le hs hl₀)]
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-((1+s)*l))).le]

end Planar.FS
