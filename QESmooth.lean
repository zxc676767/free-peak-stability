import QEGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem smooth_limit {e : ℕ → ℕ} {L c : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun j => Real.sqrt (e j:ℝ)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => c j/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => ∫ y, smooth (e j) (c j) (L j) t y ∂CX.noise) atTop
      (𝓝 (limit u v t)) := by
  unfold limit
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => (smooth_int (e j) (c j) (L j) t).aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun _ => norm_Phi _)
  filter_upwards with y
  apply QS.Phi_cont.continuousAt.tendsto.comp
    (f:=fun j => (t*L j - QL.A (c j) y)/Real.sqrt (e j:ℝ))
  have ha := (hL.const_div_atTop ((y-1)/2)).add (hc.mul_const (QL.latent y+1/3))
  rw [zero_add] at ha
  have hh := (ha.const_sub t).div hr hu.ne'
  refine hh.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with j hj
  dsimp only [Pi.div_apply,QL.A]
  rw [← div_div_div_cancel_right₀ hj.ne' (t*L j - _) _,sub_div (t*L j) _ (L j),
    mul_div_cancel_right₀ _ hj.ne',add_div,mul_div_right_comm (c j)]

end Planar.QE
