import TATelescope

/-! The regime may approach the negative integrability threshold.
Divergence of the rescaled gap already implies eventual admissibility. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Planar.TA
open Ref
variable {s C : ℕ → ℝ}

theorem admissible
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 0 < 1+(n:ℝ)*s n := by
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
  exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)

theorem scale_inv (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => (scale n (s n))⁻¹) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
    (1:ℝ) : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0))
  have hh := h.add hs
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [scale,inv_div]
  field_simp
  ring

theorem scale_large (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => scale n (s n)) atTop atTop := by
  have hh : Tendsto (fun n => (scale n (s n))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨scale_inv hs,?_⟩
    filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
    exact inv_pos.mpr (scale_pos hn' hn)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp hh

theorem endpoint_ratio
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => term n (s n) / scale n (s n)) atTop (𝓝 0) := by
  apply (hg.const_div_atTop 1).congr'
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  have h' : 0 < (n:ℝ) := by exact_mod_cast hn'
  unfold term scale
  field_simp
  ring

theorem largest_ratio (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => largest n (s n) / scale n (s n)) atTop (𝓝 0) := by
  have hh := ((scale_large hs hg).const_div_atTop 1).max (endpoint_ratio hg)
  rw [max_self] at hh
  apply hh.congr'
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  exact max_div_div_right (scale_pos hn' hn).le _ _

theorem variance_ratio (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => sigma2 n (s n) / scale n (s n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (largest_ratio hs hg)
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  have hp := scale_pos hn' hn
  rw [Real.norm_eq_abs,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (error_le hn) hp.le

theorem variance_equivalent (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    (fun n => sigma2 n (s n)) ~[atTop] (fun n => (n:ℝ)/(1+(n:ℝ)*s n)) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr (variance_ratio hs hg)
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  exact (scale_pos hn' hn).ne'

theorem variance_large (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => sigma2 n (s n)) atTop atTop :=
  (variance_equivalent hs hg).symm.tendsto_atTop (scale_large hs hg)

end Planar.TA
