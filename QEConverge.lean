import QEGap
import QESmooth
import QEError
import QEMoment
import QSThreshold

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem converge {P : ℕ → Measure ℝ} {e : ℕ → ℕ} {L c : ℕ → ℝ}
    (hp : ∀ j, IsProbabilityMeasure (P j))
    (hi : ∀ j, Integrable (fun t : ℝ => t^2) (P j))
    (h0 : Tendsto (fun j => (∫ t, t^2 ∂P j)/(L j)^2) atTop (𝓝 0))
    (he : Tendsto e atTop atTop) (hL : Tendsto L atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun j => Real.sqrt (e j:ℝ)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => c j/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => (law (P j) (e j)).real {ω | obs (c j) (L j) ω ≤ t})
      atTop (𝓝 (limit u v t)) := by
  have hs := smooth_limit hL hu hr hc t
  have h₁ := (QS.sqrt_top.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp he)).const_div_atTop
    QG.constant
  have h₂ := (first_limit hp hi h0 hL hu hr).div_const TG.K
  have hh := h₁.add h₂
  rw [zero_div,zero_add] at hh
  have h₃ := hs.sub hh
  have h₄ := hs.add hh
  rw [sub_zero] at h₃
  rw [add_zero] at h₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₄ ?_ ?_
  · filter_upwards [he.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_gt_atTop 0)] with j hj h
    letI := hp j
    have h' := (abs_le.mp (total_error (hi j) hj h (c j) t)).1
    dsimp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply]
    linarith only [h']
  filter_upwards [he.eventually (eventually_gt_atTop 0),
    hL.eventually (eventually_gt_atTop 0)] with j hj h
  letI := hp j
  exact sub_le_iff_le_add'.mp (abs_le.mp (total_error (hi j) hj h (c j) t)).2

end Planar.QE
