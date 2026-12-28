import KMFiber

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

theorem integralLoss_int {G : E → ℝ} (hm : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hb : ∀ x, G x ≤ B) (hp : Continuous p) (L : ℝ) :
    Integrable (fun r => 2*r^2 * integralLoss G p L r) unit := by
  let μ := (volume : Measure ℝ).restrict (Icc (-L) L)
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hc : Measurable (integralLoss G p L) :=
    (hm.comp (show Measurable (fun q : ℝ × ℝ => q.1 • p q.2) by fun_prop)
      ).stronglyMeasurable.integral_prod_right'.measurable
  refine ((R_int 3).mul_const (∫ _ : ℝ, B ∂μ)).mono'
    ((show Measurable (fun r : ℝ => 2*r^2) by fun_prop).mul hc).aestronglyMeasurable ?_
  filter_upwards with r
  have hi : Integrable (fun h => G (r • p h)) μ := by
    refine (integrable_const B).mono' (hm.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_of_nonneg (hn _)]
    exact hb _
  have ha : 0 ≤ integralLoss G p L r := integral_nonneg fun h => hn _
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) ha)]
  exact mul_le_mul (by norm_num [R];nlinarith [sq_nonneg r])
    (integral_mono hi (integrable_const B) fun _ => hb _) ha (by norm_num [R]; positivity)

theorem loss_radial (hF : IsCompact F) (hg : 0 < γ) (hp : Continuous p)
    (η : ℝ) (z : E) (hL : 0 ≤ L) :
    lowerLoss F γ η z p L ≤ ∫ r, 2*r^2 * integralLoss (H γ η z F) p L r ∂unit := by
  have h := feeAt_int (diff_meas hF hp hg.le z η L) (diff_bound F _ _ _ _ hL) hg
  have hi := integralLoss_int (H_meas hF hg η z) (fun x => (H_bounds hF hg η z x).1)
    (fun x => (H_bounds hF hg η z x).2) hp L
  rw [lowerLoss,integral_prod _ h]
  refine integral_mono_ae h.integral_prod_left hi ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have hc := mul_le_mul_of_nonneg_left (one_bound hF hg hp η z hL r)
    (show (0:ℝ) ≤ 2*r^2 by positivity)
  refine le_trans (le_of_eq ?_) hc
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he (x : ℝ) : charge (r*t/γ*x) = r*charge (t/γ*x) := by
    rw [show r*t/γ*x = r*(t/γ*x) by ring,charge,charge,abs_mul,abs_of_pos hr.1]
    ring
  dsimp only [feeAt,feeUp]
  rw [he]
  norm_num [R]
  ring
end Planar.JW.Patch
