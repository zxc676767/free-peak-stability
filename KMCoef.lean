import KMSum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ B γ η : ℝ} {z : E}

def adjusted (α : ℝ) (i : Face) := if i.1 then weight i else α*(1+α)/2 * weight i

theorem adjusted_one : adjusted 1 = weight := by
  funext i
  norm_num [adjusted]

theorem adjusted_cont : Continuous adjusted := by
  rw [continuous_pi_iff]
  intro i
  unfold adjusted
  split <;> fun_prop

theorem coef_limit (hα : 0<α) (ha : α<1) :
    Tendsto (fun δ i => coef i α δ) (𝓝[>] 0) (𝓝 (adjusted α)) := by
  rw [tendsto_pi_nhds]
  intro i
  have h : ContinuousAt (fun δ : ℝ => reduce i (α-6*δ)) 0 := by
    unfold reduce
    split
    · exact continuousAt_const
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith only [ha])
  have hr := (h.continuousWithinAt (s:=Ioi 0)).tendsto.mul (region_limit i hα ha)
  change Tendsto _ _ (𝓝 (reduce i (α-6*0) * (weight i*factor i α))) at hr
  convert hr using 2
  simp only [adjusted,reduce,factor,mul_zero,sub_zero]
  split
  · ring
  have hne : 1-α ≠ 0 := by linarith only [ha]
  field_simp
  ring

theorem penalty_limit (B δ : ℝ) :
    Tendsto (fun γ => penalty B (scale B δ) δ γ) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun γ => penalty B (scale B δ) δ γ) := by unfold penalty;fun_prop
  simpa only [penalty,mul_zero] using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto

end Planar.JW.Patch
