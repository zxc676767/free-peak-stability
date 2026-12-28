import KMLoss

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

theorem loss_input_meas (hγ : 0≤γ) (hF : IsCompact F) (z : E) (η : ℝ) :
    Measurable (Function.uncurry (loss γ η z F)) := by
  have hf := (normalized (by norm_num : 0<1+3*(0:ℝ)) hγ).1
  have hi : MeasurableSet {q : ℝ×E | γ • z + q.1 • q.2 ∈ model γ η q.1} := by
    simp only [input_iff hγ]
    exact measurableSet_le (by fun_prop) (hf.usc.measurable.comp
      (show Measurable (fun q : ℝ×E => γ • z + q.1 • q.2) by fun_prop))
  have hk : Measurable (fun q : ℝ×E =>
      (model γ η q.1).indicator (fun _ => (1:ℝ)) (γ • z + q.1 • q.2)) := by
    exact Measurable.ite hi measurable_const measurable_const
  have hj : Measurable (fun q : ℝ×E => F.indicator (fun _ => (1:ℝ)) q.2) := (show Measurable (F.indicator (fun _ => (1:ℝ))) from
    measurable_const.indicator hF.measurableSet).comp measurable_snd
  have hw := hk.sub hj
  exact Measurable.mul (show Measurable (fun q : ℝ×E => pdf 2 q.1*(q.1/γ)) by
    unfold pdf;fun_prop) ((continuous_abs.measurable.comp hw).sub (measurable_const.mul hw))

theorem gauge_iff (hg : Law 0 g) (hF : PR.Solid F) (h₀ : 0∈F)
    (hG : g=TD.gauge 0 (M g) F (γ • z)) (ht : 0<t) (x : E) :
    M g*Real.exp (-t) ≤ g (γ • z + t • x) ↔ x∈F := by
  have hw := (congrArg (fun G => M g * Real.exp (-t) ≤ G (γ • z + t • x)) hG).to_iff.trans
    (TD.level_gauge hg.M_eq.1 hF h₀ ht)
  simpa only [Ref.T,if_true,shell_iff ht,add_sub_cancel_left,inv_smul_smul₀ ht.ne'] using hw

theorem loss_positive (hγ : 0<γ) (η : ℝ) (z : E) (F : Set E) (ht : 0<t) (x : E) :
    0≤loss γ η z F t x :=
  mul_nonneg (mul_nonneg (pdf_nn _ ht.le) (div_pos ht hγ).le) (charge_nn _)

end Planar.JW.Patch
