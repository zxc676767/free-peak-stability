import HDHighFinal
import HDLowBound

/-! Matching the upper parameter. The nonnegative lifted variance
already bounds the displacement from (1-θ)n uniformly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD
open BP

variable {n : ℕ} {θ x c : ℝ}

theorem high_residual (ht : θ ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hc : 0 < c)
    (he : avg n (BP.high 0 c) = θ*(n:ℝ)) :
    c - (1-θ)*(n:ℝ) = r n c ∧ 0 < r n c ∧ r n c ≤ 2/θ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hd,hv⟩ := high_formula n hc
  have h := high_nonneg_lift n hc
  rw [hv,he] at h
  rw [he] at hd
  refine ⟨by linarith only [hd],r_pos n hc,?_⟩
  apply (le_div_iff₀ ht.1).mpr
  apply le_of_mul_le_mul_right _ (one_pos.trans_le hn')
  linarith only [h,hn']

variable {b : ℕ → ℝ}

theorem high_scale (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (he : ∀ᶠ n in atTop, avg n (BP.high 0 (b n)) = θ*(n:ℝ)) :
    Tendsto (fun n => b n / (n:ℝ)) atTop (𝓝 (1-θ)) := by
  apply residual_scale (C:=2/θ)
  filter_upwards [hp,he,eventually_gt_atTop 0] with n hc h hn
  obtain ⟨hd,hr,hb⟩ := high_residual ht hn hc h
  rw [hd]
  exact ⟨hr.le,hb⟩

theorem tail_limit (h : x < 1) (hp : ∀ᶠ n in atTop, 0 < b n)
    (hx : Tendsto (fun n => b n / (n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => H n (b n) / (n.factorial:ℝ)) atTop (𝓝 1) := by
  have hi := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1))
  rw [add_zero] at hi
  have hd := hi.sub hx
  have hpos := sub_pos.mpr h
  have ht := (hi.div (hd.pow 2) (pow_ne_zero 2 hpos.ne')).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hg : Tendsto (fun n => G n (b n) / (n.factorial:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hp] with n hc
      exact div_nonneg (G_pos n hc).le (by positivity)
    · filter_upwards [eventually_gt_atTop 0,hx.eventually_lt_const h] with n hn hc
      have hn' : 0 < (n:ℝ) := by positivity
      have hle : b n < (n:ℝ)+1 := by linarith only [(div_lt_iff₀ hn').mp hc]
      apply (gamma_chebyshev n hle).trans_eq
      rw [Pi.div_apply]
      have hne : 1+1/(n:ℝ)-b n/n ≠ 0 := by
        exact (sub_pos.mpr (hc.trans (lt_add_of_pos_right _ (one_div_pos.mpr hn')))).ne'
      have hd' := sub_pos.mpr hle
      field_simp
      ring
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).sub hg
  rw [sub_zero] at hz
  apply hz.congr'
  filter_upwards [hp] with n hc
  have hf : 0 < (n.factorial:ℝ) := by positivity
  field_simp
  linarith only [G_add_H n hc.le]

end Planar.HD
