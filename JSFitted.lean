import JSControl

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem trial_error (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => weight n (profile s f) (trial s u v f)) =O[near n s] excess s := by
  have hm := residual_excess hn hs h
  have hl := (strict_bigO (smooth_sum hs)
    (offset_limit hn hs h) (matched_limit hn hs)).trans hm.2.2
  have ht : (fun f => weight n (secant s u v f) (trial s u v f)) =O[near n s] excess s := by
    apply big_of_abs (bounded_mul ((slope_limit hn hs h).pow n) hl)
    filter_upwards [near_cross hn hs h,near_matched hn hs one_pos] with f hc hf
    exact weight_model hs hc.2.1 hf.1.1.le hc.1
  apply big_of_le (hm.1.add ht)
  filter_upwards [near_cross hn hs h,near_matched hn hs one_pos] with f hc hf
  exact ⟨weight_nn _ _ _,weight_triangle hs hc.2.2.first hc.2.2.second
    ((high_arc s hf.1.1.le).mul hc.1)⟩

theorem trial_mass (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => moment n (trial s u v f) 0-1) =O[near n s] excess s := by
  refine IsBigO.trans (IsBigO.of_bound' ?_) (trial_error hn hs h)
  filter_upwards [near_data n s,near_cross hn hs h,near_matched hn hs one_pos] with f hh hc hf
  have hm := moment_small hs hc.2.2.first ((high_arc s hf.1.1.le).mul hc.1) (by decide : 0≤1)
  rw [profile_mass hh.1 hn] at hm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (weight_nn _ _ _)]
  exact hm

theorem fitted_error (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    (fun f => weight n (profile s f) (fitted s f)) =O[near n s] excess s := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  have hr : ContDiffAt ℝ 1 (ratio n s) 0 :=
    (smooth_sum hs).div (smooth_moment hs (by decide : 0≤2)) (mass_pos (high_arc s le_rfl) hs).ne'
  have ht : (fun f => weight n (trial s u v f) (fitted s f)) =O[near n s] excess s := by
    apply big_of_abs (bounded_mul (hr.continuousAt.tendsto.comp (matched_limit hn hs))
      (trial_mass hn hs h))
    filter_upwards [near_cross hn hs h,near_matched hn hs one_pos] with f hc hf
    rw [mul_comm]
    exact weight_normalize hn hs hf.1.1.le hc.1
  apply big_of_le ((trial_error hn hs h).add ht)
  filter_upwards [near_cross hn hs h,near_matched hn hs one_pos] with f hc hf
  have ha := high_arc s hf.1.1.le
  exact ⟨weight_nn _ _ _,weight_triangle hs hc.2.2.first (ha.mul hc.1)
    (ha.mul (scaleN_pos hs hf.1.1.le))⟩

end Planar.JS
