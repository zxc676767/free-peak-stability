import VFTV
import VFPeak

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

def window (n : ℕ) (s a d : ℝ) := ∫ x in a..a+d, ref n s x

theorem shift_integral (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) (ha : 0 ≤ a) :
    retain n s d * probe n s (T (-s) d) a =
      window n s a d - small n s 0 d * (1-small n s 0 a) := by
  have h := p_cont n s
  have hi : IntegrableOn (flat n s (T (-s) d)) (Ioc 0 a) := (density_stats hs (T_pos (-s) hd).le).1.mono_set Ioc_subset_Ioi_self
  have hj : IntegrableOn (ref n s) (Ioc 0 a) := (ref_stats hs).1.mono_set Ioc_subset_Ioi_self
  have hm : retain n s d * (∫ x in Ioc (0:ℝ) a, flat n s (T (-s) d) x) =
      ∫ x in d..d+a, ref n s x := by
    rw [← integral_const_mul]
    simp_rw [← (ratio_density hs hd).2]
    rw [← intervalIntegral.integral_of_le ha,intervalIntegral.integral_comp_add_left,add_zero]
  rw [probe,integral_sub hi.integrable hj.integrable,mul_sub,hm]
  rw [show retain n s d = 1-small n s 0 d from rfl,small,small,window]
  simp only [pow_zero,mul_one]
  rw [← intervalIntegral.integral_of_le hd.le,← intervalIntegral.integral_of_le ha,add_comm a d]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ:=volume) (0:ℝ) d) (h.intervalIntegrable (μ:=volume) d (d+a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ:=volume) (0:ℝ) a) (h.intervalIntegrable (μ:=volume) a (d+a))
  linarith only [h₁,h₂]

theorem window_limit (n : ℕ) (s a : ℝ) :
    Tendsto (fun d => window n s a d / d) (𝓝[>] 0) (𝓝 (ref n s a)) := by
  have h := p_cont n s
  have hh := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable a a) (h.stronglyMeasurableAtFilter volume _) h.continuousAt
  simpa only [window,intervalIntegral.integral_same,sub_zero,smul_eq_mul,div_eq_inv_mul]
    using hh.tendsto_slope_zero_right

theorem window_upper (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a) (hd : 0 < d) :
    window n s a d ≤ peak n s*d := by
  rw [window,intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le)]
  have hi := (p_cont n s).integrableOn_Icc (a:=a) (b:=a+d) (μ:=volume)
  have hj := (continuous_const (y:=peak n s)).integrableOn_Icc (a:=a) (b:=a+d) (μ:=volume)
  refine (setIntegral_mono_on (hi.mono_set Ioc_subset_Icc_self) (hj.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun y hy => peak_bound hn hs (ha.trans hy.1))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hd.le,mul_comm]

end Planar.V.Flat
