import TAScaling

/-! The central scale and two small parameters of the local expansion. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Planar.TA
open Ref
variable {s C : ℕ → ℝ}

def tau (n : ℕ) (s : ℝ) := Real.sqrt (scale n s)

theorem tau_pos {n : ℕ} {s : ℝ} (hn : 0 < n) (hh : 0 < 1+(n:ℝ)*s) : 0 < tau n s :=
  Real.sqrt_pos.mpr (scale_pos hn hh)

theorem tau_sq {n : ℕ} {s : ℝ} (hn : 0 < n) (hh : 0 < 1+(n:ℝ)*s) :
    tau n s ^ 2 = (n:ℝ)/(1+(n:ℝ)*s) := Real.sq_sqrt (scale_pos hn hh).le

theorem tau_large (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => tau n (s n)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(scale_large hs hg).eventually (eventually_ge_atTop (b^2))] with n hn
  exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b) ▸ Real.sqrt_le_sqrt hn)

theorem tau_div (_hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => tau n (s n)/(n:ℝ)) atTop (𝓝 0) := by
  have ht := (hg.const_div_atTop 1).sqrt
  rw [Real.sqrt_zero] at ht
  apply ht.congr'
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hv := tau_pos hn' hn
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,tau_sq hn' hn]
  field_simp
  ring

theorem s_tau (hs : Tendsto s atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*s n)) atTop atTop) :
    Tendsto (fun n => s n * tau n (s n)) atTop (𝓝 0) := by
  have ht := ((tau_large hs hg).const_div_atTop 1).sub (tau_div hs hg)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [admissible hg,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hv := tau_pos hn' hn
  have he := (eq_div_iff hn.ne').mp (tau_sq hn' hn)
  field_simp
  linarith only [he]

end Planar.TA
