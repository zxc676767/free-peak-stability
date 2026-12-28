import FSEarly
import FSWedgeLower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

open CX
variable {l δ : ℝ}

theorem early_shift (hs : 0 < 1+s) (hl : 0 ≤ l) (hd : l ≤ δ) :
    early s l δ = Real.exp (-δ) * (∫ y, T s l - FSH.base s l -
      FSH.slope s l*(T s δ + Real.exp (-s*δ)*T s y) ∂noise) := by
  rw [early_tail hs hl (hl.trans hd),noise_int,integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ δ,
    ← integral_indicator measurableSet_Ioi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : 0 < y
  · rw [indicator_of_mem (show δ+y ∈ Ioi δ from lt_add_of_pos_right _ hy),
      indicator_of_mem (mem_Ioi.mpr hy),residual,
      min_eq_right ((T_strict s).monotone (show l ≤ δ+y by linarith only [hd,hy])),
      T_add,neg_add,Real.exp_add]
    ring
  rw [indicator_of_not_mem (show y ∉ Ioi (0:ℝ) from hy),mul_zero,
    indicator_of_not_mem (show δ+y ∉ Ioi δ from not_lt.mpr (add_le_of_nonpos_right (not_lt.mp hy)))]

theorem early_formula (hs : 0 < 1+s) (hl : 0 ≤ l) (hd : l ≤ δ) (hc : (1+s)*l^2 ≤ 2) :
    early s l δ = Real.exp (-δ)*Real.exp (-(max s 0)*δ)*wedge s l := by
  have hint : Integrable (fun y => T s δ + Real.exp (-s*δ)*T s y) noise :=
    (integrable_const _).add ((lin_int hs).const_mul _)
  rw [early_shift hs hl hd,integral_sub (integrable_const _) (hint.const_mul _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,
    integral_add (integrable_const _) ((lin_int hs).const_mul _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,lin_mean hs]
  have he : Real.exp (-(max s 0)*δ) = 1 - max s 0*T s δ := by
    rcases le_total s 0 with h|h
    · simp [max_eq_right h]
    rw [max_eq_left h]
    linarith only [FSH.t_id s δ]
  have he' : Real.exp (-s*δ) = 1 - s*T s δ := by linarith only [FSH.t_id s δ]
  rw [he,he',FSH.base,slope_wedge hs hc,wedge_eq hs]
  field_simp
  ring

theorem near_early (hs : 0 < 1+s) {b : ℝ} (hb : b < 1/2) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ l : ℝ, 0 ≤ l → l ≤ δ →
      b*(Real.exp (-((1+s)*l))*l^2) ≤ early s l δ := by
  have he : Continuous (fun δ : ℝ => Real.exp (-δ)*Real.exp (-(max s 0)*δ)/2) := by fun_prop
  have hc : Continuous (fun δ : ℝ => (1+s)*δ^2) := by fun_prop
  have h₁ := (he.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have h₂ := (hc.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [neg_zero,mul_zero,Real.exp_zero,one_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h₁ h₂
  filter_upwards [h₁.eventually (eventually_gt_nhds hb),
    h₂.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<2))] with δ he' hc'
  intro l hl hd
  have hle : (1+s)*l^2 ≤ 2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hd 2) hs.le).trans hc'.le
  rw [early_formula hs hl hd hle]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wedge_lower hs hl) (by positivity :
      0 ≤ Real.exp (-δ)*Real.exp (-(max s 0)*δ)))
  linarith only [mul_le_mul_of_nonneg_right he'.le
    (mul_nonneg (Real.exp_pos (-((1+s)*l))).le (sq_nonneg l))]

end Planar.FS
