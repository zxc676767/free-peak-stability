import VFLimits
import MTWeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem small_param (s : ℝ) : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ BP.interval (-s) := by
  have hc : Continuous (fun c : ℝ => -s*c) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_lt_nhds (show -s*0 < 1 by simp))]
    with c h h'
  exact ⟨h,h'⟩

theorem delta_zero (s : ℝ) : Tendsto (BP.time (-s)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(small_param s).mono fun _ hc => MT.time_pos hc⟩
  unfold BP.time
  by_cases h : -s = 0
  · simp only [if_pos h]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ContinuousAt (fun c : ℝ => 1- -s*c) 0 := by fun_prop
  have hb := ((ha.log (by norm_num)).neg.div_const (-s)).tendsto
  simp only [mul_zero,sub_zero,Real.log_one,neg_zero,zero_div] at hb
  simp only [if_neg h]
  exact hb.mono_left nhdsWithin_le_nhds

theorem unslide {f : ℝ → ℝ} (hf : Tendsto (fun d => f (T (-s) d)/d^k) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun c => f c/c^k) (𝓝[>] 0) (𝓝 a) := by
  have h := (hf.div ((T_ratio (-s)).pow k) (by simp)).comp (delta_zero s)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [small_param s] with c hc
  have hp := MT.time_pos hc
  have hc' := hc.1
  simp only [Function.comp_apply,Pi.div_apply,T_time hc,div_pow]
  field_simp

end Planar.V.Flat
