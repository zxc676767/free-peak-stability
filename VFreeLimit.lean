import VFreeScale

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Free
open BP Ref ND Dimension
variable {n : ℕ} {s c d R : ℝ} {f g : Space n → ℝ}
  {z : Space n} {K : Set (Space n)}


theorem lost_limit (n : ℕ) (s : ℝ) :
    Tendsto (fun c => lost n s c / c^(n+1)) (𝓝[>] 0)
      (𝓝 ((1 / moment n (T s) 0) / ((n:ℝ)+1))) := by
  apply Flat.unslide (s:=s)
  simpa only [lost,time_T,pow_zero] using Flat.small_limit n s 0

theorem top_limit (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Tendsto (top n s) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := ht.comp (Flat.delta_zero s)
  have hr := (Flat.retain_limit n s).comp (Flat.delta_zero s)
  have hm := (((hr.mul hd.rexp).mul ((hd.const_mul s).rexp.pow n)).mul_const
    (moment n (T s) 0))
  rw [mul_zero,Real.exp_zero,one_pow,one_mul,one_mul,one_mul] at hm
  have hl := (ht.pow n).div hm (mass_pos (T_arc s) hs).ne'
  rw [zero_pow hn.ne',zero_div] at hl
  apply hl.congr'
  filter_upwards [Flat.small_param s] with c hc
  simp only [Pi.div_apply,Function.comp_apply, top,mass_scale hs (MT.time_pos hc),T_time hc]

theorem bounds_limit {a : ℝ → ℝ} (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : ∀ᶠ c in 𝓝[>] (0:ℝ), lost n s c*(1-top n s c) ≤ a c ∧ a c ≤ lost n s c) :
    Tendsto (fun c => a c/c^(n+1)) (𝓝[>] 0) (𝓝 ((1 / moment n (T s) 0) / ((n:ℝ)+1))) := by
  have hu := lost_limit n s
  have hl := hu.mul ((top_limit hn hs).const_sub 1)
  rw [sub_zero,mul_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h,self_mem_nhdsWithin] with c hc hc'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc.1 (pow_pos hc' _).le
  filter_upwards [h,self_mem_nhdsWithin] with c hc hc'
  exact div_le_div_of_nonneg_right hc.2 (pow_pos hc' _).le

end Planar.V.Free
