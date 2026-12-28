import XYBase

noncomputable section
namespace Planar.XY
variable {a k g p v x : ℝ}

def corr (a : ℝ) := (a+1/2)/(a+1)*((3*a-1)^2/(17*a^2+2*a+1))

theorem corr_nonneg (ha : 0<a) : 0 ≤ corr a := by unfold corr; positivity

theorem corr_small (ha : 1/2<a) (ha₁ : a≤1) : corr a ≤ 3/20 := by
  have ha₀ : 0<a := by linarith
  have hh : 0≤129*a^2+42*a-7 := by linarith only [ha,sq_nonneg a]
  unfold corr
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_nonneg (sub_nonneg.mpr ha₁) hh]

theorem quartic (ha : 1≤a) (hb : a≤18/7) :
    0 ≤ -270*a^4+863*a^3-379*a^2+37*a-51 := by
  let x := a-1
  have hx : 0≤x := sub_nonneg.mpr ha
  have hx' : x≤8/5 := by unfold x;linarith
  have ht : 0≤200+788*x+590*x^2-217*x^3-270*x^4 := by
    have h₁ := mul_le_mul_of_nonneg_right hx' hx
    have h₂ := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
    have h₃ := mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 3)
    have hz : (0:ℝ) ≤ 200 := by norm_num
    linear_combination 270*h₃ + 649*h₂ + 2242/5*h₁ + 1764/25*hx + hz
  unfold x at ht
  linarith only [ht]

theorem corr_large (ha : 1≤a) (hb : a≤18/7) :
    (a+1)*(18/25+3/5*(a+1)*corr a) ≤ 2*a := by
  have ha₀ := zero_lt_one.trans_le ha
  have hh := quartic ha hb
  have he : 50*(17*a^2+2*a+1)*(2*a-(a+1)*(18/25+3/5*(a+1)*corr a)) =
      -270*a^4+863*a^3-379*a^2+37*a-51 := by
    unfold corr
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ hh)
    (show 0<50*(17*a^2+2*a+1) by positivity))

theorem algebra (ha : 0<a) (hk : 0<k) (hg : 0<g) (hp : 0<p)
    (h₁ : k≤v) (h₂ : g≤v) (h₃ : a*k≤v) (h₄ : (2*a)*g≤(a+1)*v)
    (hv : v≤6/5*p*Real.sqrt a)
    (ht : 1/2<a → k ≤ v/(2*a)+((a+1/2)/(a+1)*((3*a-1)^2/(17*a^2+2*a+1)))*p) :
    k*g ≤ p^2 := by
  have hv₀ := hk.trans_le h₁
  have hv₂ : v^2≤36/25*a*p^2 := by
    refine (pow_le_pow_left₀ hv₀.le hv 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt ha.le]
    ring
  rcases le_or_gt a (25/36) with hl|hl
  · linarith only [mul_le_mul h₁ h₂ hg.le hv₀.le,hv₂,mul_le_mul_of_nonneg_right hl (sq_nonneg p)]
  rcases le_or_gt (18/7) a with hu|hu
  · apply le_of_mul_le_mul_left _ (show 0<2*a^2 by positivity)
    linarith only [mul_le_mul h₃ h₄ (by positivity) hv₀.le,
      mul_le_mul_of_nonneg_left hv₂ (show 0≤a+1 by positivity),
      mul_le_mul_of_nonneg_right hu (show 0≤a*p^2 by positivity)]
  have haa : 1/2<a := by linarith
  have hkt : 2*a*k ≤ v+2*a*corr a*p := by
    have h := mul_le_mul_of_nonneg_left (ht haa) (show 0≤2*a by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)] at h
    unfold corr
    linarith only [h]
  have hJ := corr_nonneg ha
  rcases le_total a 1 with h|h
  · have hvl : v≤6/5*p := hv.trans (mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.mpr h))
    have hmv := mul_le_mul (corr_small haa h) hvl hv₀.le (by norm_num)
    apply le_of_mul_le_mul_left _ (show 0<2*a by positivity)
    linarith only [mul_le_mul hkt h₂ hg.le (by positivity),hv₂,
      mul_le_mul_of_nonneg_left hmv (show 0≤2*a*p by positivity),
      mul_pos ha (sq_pos_of_pos hp)]
  have hs : Real.sqrt a ≤ (a+1)/2 := by
    linarith only [sq_nonneg (Real.sqrt a-1),Real.sq_sqrt ha.le]
  have hv' : v≤3/5*p*(a+1) :=
    hv.trans ((mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ)≤6/5*p)).trans_eq (by ring))
  apply le_of_mul_le_mul_left _ (show 0<4*a^2 by positivity)
  linarith only [mul_le_mul hkt h₄ (by positivity) (by positivity),
    mul_le_mul_of_nonneg_left hv₂ (show 0≤a+1 by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0≤2*a*corr a*p*(a+1) by positivity),
    mul_le_mul_of_nonneg_right (corr_large h hu.le) (show 0≤2*a*p^2 by positivity)]

end Planar.XY
