import TAScale

/-! The largest single coordinate is negligible in the original and
lifted sums. The two versions of the final scaling are equivalent. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Planar.TA
open Ref
variable {s C : ℕ → ℝ}

theorem lifted_ratio (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => (sigma2 n (s n)+1)/scale n (s n)) atTop (𝓝 1) := by
  have hh := (variance_ratio hs hg).add ((scale_large hs hg).const_div_atTop 1)
  simpa only [add_zero,add_div] using hh

theorem negligible (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => largest n (s n)/sigma2 n (s n)) atTop (𝓝 0) ∧
    Tendsto (fun n => largest n (s n)/(sigma2 n (s n)+1)) atTop (𝓝 0) := by
  have aux {W : ℕ → ℝ} (hw : Tendsto (fun n => W n / scale n (s n)) atTop (𝓝 1)) :
      Tendsto (fun n => largest n (s n)/W n) atTop (𝓝 0) := by
    have hh := (largest_ratio hs hg).div hw one_ne_zero
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
    exact div_div_div_cancel_right₀ (scale_pos hn' hn).ne' _ _
  exact ⟨aux (variance_ratio hs hg),aux (lifted_ratio hs hg)⟩

theorem largest_small (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) :
    Tendsto (fun n => term (j n) (s n)/sigma2 n (s n)) atTop (𝓝 0) := by
  have hv := (variance_large hs hg).eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ (negligible hs hg).1
  · filter_upwards [admissible hg,hv,hj] with n hn hp hj'
    exact (div_pos (term_pos (smaller hn hj')) hp).le
  filter_upwards [admissible hg,hv,hj] with n hn hp hj'
  exact div_le_div_of_nonneg_right (term_le hn hj') (le_of_lt hp)

theorem final_scaling (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop)
    (hc : Tendsto (fun n => Real.sqrt (sigma2 n (s n))*C n) atTop (𝓝 (Real.sqrt (Real.pi/8)))) :
    C ~[atTop] (fun n : ℕ => Real.sqrt (Real.pi*(1+(n:ℝ)*s n)/(8*(n:ℝ)))) := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (Real.pi*(1+(n:ℝ)*s n)/(8*(n:ℝ))) := by
    filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
    positivity
  have h₁ := (variance_ratio hs hg).sqrt
  rw [Real.sqrt_one] at h₁
  have h₂ := (h₁.mul_const (Real.sqrt (Real.pi/8)))
  rw [one_mul] at h₂
  have hz : 0 < Real.sqrt (Real.pi/8) := by positivity
  have hh := hc.div h₂ hz.ne'
  rw [div_self hz.ne'] at hh
  apply (isEquivalent_iff_tendsto_one (hp.mono fun _ h => h.ne')).mpr
  apply hh.congr'
  filter_upwards [admissible hg,eventually_gt_atTop 0,
    (variance_large hs hg).eventually (eventually_gt_atTop 0)] with n hn hn' hv
  have hv' : 0 < sigma2 n (s n) := hv
  have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
  have ht := scale_pos hn' hn
  have he : Real.pi*(1+(n:ℝ)*s n)/(8*(n:ℝ)) = (Real.pi/8)/scale n (s n) := by
    unfold scale
    field_simp
  simp only [Pi.div_apply]
  rw [he,Real.sqrt_div hv'.le,Real.sqrt_div (by positivity : 0 ≤ Real.pi/8)]
  field_simp
  ring

end Planar.TA
