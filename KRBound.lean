import KNResult
import KMHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

theorem bounded_of_norm (he : |η|≤D) (hz : ‖z‖≤D) : Bounded (6*(1+D)) η z := by
  have hp := (norm_nonneg z).trans hz
  have hv (i : Fin 3) : |z i|≤D := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans hz
  refine ⟨by linarith,?_⟩
  rintro ⟨q,j⟩
  have hx := abs_le.mp (hv 0)
  have hy := abs_le.mp (hv 1)
  have hw := abs_le.mp (hv 2)
  rw [abs_le] at he
  cases q
  · simpa [rate,outer] using ((hv j).trans (show D≤6*(1+D) by linarith))
  fin_cases j <;> norm_num [rate,outer,Warp.speed,Warp.a,Warp.b,Warp.k,abs_le]
  all_goals constructor <;> linarith

theorem mass_zero : JW.mass 0 0=6*Warp.V := by
  have h : FG.J 3 0 0=6 := by rw [FG.J,BL.linear_moment];norm_num [Nat.factorial]
  norm_num [JW.mass,FG.series,h,mul_comm]

theorem peak_uniform (D : ℝ) {p : ℝ} (hp : p<1/(6*Warp.V)) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ η, |η|≤D → p<cmpPeak γ η := by
  have hc : Continuous (JW.mass 0) := by unfold JW.mass FG.series FG.rest;fun_prop
  have hv := constants.1
  have hx := hc.tendsto 0
  rw [mass_zero] at hx
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div hx (by positivity)
  have hm := ht.mul ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul_const (-D)).rexp
  rw [zero_mul,Real.exp_zero,mul_one] at hm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hm.eventually (eventually_gt_nhds hp))] with γ hγ hh
  intro η hη
  have h := (show 0<γ from hγ).le
  obtain ⟨hf,he,_⟩ := normalized (by norm_num : 0<1+3*(0:ℝ)) h
  rw [cmpPeak]
  apply lt_of_lt_of_le (b:=M (lawFn 0 γ)*Real.exp (γ*(-D))) (by rw [he];exact hh)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_le.mp hη).1 h)) hf.M_eq.1.le

end Planar.JW.Patch
