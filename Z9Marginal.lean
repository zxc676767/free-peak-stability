import Z9Frame
import Z9Rev
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

namespace Frame
variable (H : Frame D X p q w b)
include H

theorem test_z (hh : Measurable h) (hb : Bounded h) :
    (∫ x, h (X x)*zed p q w x ∂D) =
    ((∫ x, h x ∂(wt D q).map X) - (∫ x, h x ∂(wt D p).map X))/w := by
  obtain ⟨C,hc⟩ := hb
  have hu : ∃ c, ∀ x, ‖h (X x)‖ ≤ c := ⟨C,fun x => by
    simpa only [Real.norm_eq_abs] using hc (X x)⟩
  have hm : AEStronglyMeasurable (fun x => h (X x)) D := (hh.comp H.mono.measurable).aestronglyMeasurable
  rw [integral_map H.mono.measurable.aemeasurable hh.aestronglyMeasurable,
    integral_map H.mono.measurable.aemeasurable hh.aestronglyMeasurable,
    wt_int H.qm H.qn,wt_int H.pm H.pn]
  simp only [zed,← mul_div_assoc,mul_sub,integral_div]
  rw [integral_sub (H.iq.bdd_mul hm hu) (H.ip.bdd_mul hm hu)]

theorem mpos : 0 < mass D (zed p q w) := H.ztrend.nz (H.zx.trans_ne one_ne_zero)

theorem marginals : Marginals ((wt D p).map X) ((wt D q).map X) b w
    (mass D (zed p q w)) (normRev D X (zed p q w)) (coupling D X (ell X p q w)) := by
  refine ⟨H.ztrend.prob H.mpos,H.ztrend.rev_order,H.mpos,?_,H.ltrend.finite,
    H.ltrend.ordered H.ip H.hp H.xp H.zp H.lx,?_⟩
  · intro h hh hb
    exact (H.ztrend.rev_act H.mpos hh hb).trans (H.test_z hh hb)
  intro h hh hb
  rw [H.ltrend.act hh hb,← H.test_z hh hb,
    integral_map (f:=fun x => x*h x) H.mono.measurable.aemeasurable (measurable_id.mul hh).aestronglyMeasurable,
    wt_int H.pm H.pn]
  obtain ⟨C,hc⟩ := hb
  have hi : Integrable (fun x => h (X x)*(X x*p x)) D := by
    apply H.xp.bdd_mul (hh.comp H.mono.measurable).aestronglyMeasurable
    exact ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hc (X x)⟩
  simp only [ell,mul_sub]
  rw [integral_sub (H.ztrend.bound_int hh ⟨C,hc⟩) hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

end Frame
end Planar.Z9
