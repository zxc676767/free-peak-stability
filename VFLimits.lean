import VFRaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem bias_limit (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (fun d => bias n s d / d^(n+1)) (𝓝[>] 0)
      (𝓝 ((Center.mu n s + 1) * (1 / moment n (T s) 0 / ((n:ℝ)+1)))) := by
  have ht := (((small_limit n s 0).const_mul (Center.mu n s+1)).sub (small_limit n s 1)).div
    (retain_limit n s) one_ne_zero
  simp only [pow_zero,pow_one,zero_div,sub_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  simp only [Pi.div_apply]
  rw [div_eq_iff (ratio_density hs hd).1.ne',div_mul_eq_mul_div,mul_comm (bias n s d),
    bias_eq hs hd,sub_div,mul_div_assoc]

theorem loss_limit (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (fun d => loss n s (T (-s) d) / d) (𝓝[>] 0) (𝓝 1) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub ((bias_limit hs).mul (hi.pow n))
  rw [zero_pow hn.ne',mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hp : 0 < d := hd
  rw [bias,pow_succ]
  field_simp
  ring

theorem small_div (hn : 0 < n) (s : ℝ) :
    Tendsto (fun d => small n s 0 d / d) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (small_limit n s 0).mul (hi.pow n)
  rw [zero_pow hn.ne',mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hp : 0 < d := hd
  rw [pow_succ]
  field_simp
  ring

theorem bias_zero (hs : 0 < 1+(n:ℝ)*s) : Tendsto (bias n s) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (bias_limit hs).mul (hi.pow (n+1))
  rw [zero_pow (by omega : n+1 ≠ 0),mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact div_mul_cancel₀ _ (pow_pos hd _).ne'

theorem gap_limit (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (fun d => gap n s (T (-s) d) / d^(n+1)) (𝓝[>] 0) (𝓝 (coeff n s)) := by
  let B := Center.mu n s+1
  let M := sigma2 n s+1+B^2
  have ht := (((small_limit n s 2).sub ((small_limit n s 0).const_mul M)).div
      (retain_limit n s) one_ne_zero).add
    ((bias_limit hs).mul ((bias_zero hs).const_add (2*B)))
  have he : coeff n s = ((0:ℝ)^2 / moment n (T s) 0 / ((n:ℝ)+1) -
      M*(0^0 / moment n (T s) 0 / ((n:ℝ)+1)))/1 +
      (B*(1 / moment n (T s) 0 / ((n:ℝ)+1)))*(2*B+0) := by
    simp only [M,B,coeff,pow_zero]
    rw [div_mul_eq_div_div]
    ring
  rw [he]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [gap_eq hs hd]
  simp only [Pi.div_apply]
  unfold M B
  ring

end Planar.V.Flat
