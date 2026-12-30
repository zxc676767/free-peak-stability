import Z9SStein
import Z9SPrimitive
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


/-- For the standardized input and its actual exponential convolution,
the two signed marginal identities supply every analytic field of Pairing.
The same coupling works at all real thresholds and for both signs. -/
theorem Marginals.pairing (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (hb : 0 < b) (hw : 0 < w)
    (H : Marginals (law f b) (smooth (law f b) w) b w m ν ρ) :
    Pairing f b w m (smooth (law f b) w) ν ρ := by
  letI := law_prob hf b
  letI := smooth_prob (P:=law f b) w
  letI := H.prob
  have hp := primitive hw H.pos H.order H.correction
  obtain ⟨hi,hj,h₁,h₂⟩ := law_moments hn hf hv hb
  obtain ⟨hs,he⟩ := smooth_moments hi hj h₁ h₂ w
  refine ⟨inferInstance,hs,he,H.prob,H.order,hp,H.finite,H.pair,?_,?_⟩
  · intro t
    exact (push_test hf b t (show Measurable (fun x : ℝ => x) from measurable_id)).trans
      (H.original hp hi hw t)
  intro t
  exact (push_test hf b t measurable_neg).trans (H.reversed hp hi hw t)

end Planar.Z9S