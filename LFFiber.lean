import LFGap
import LFCut

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def scale (B L : ℝ) := B/L

theorem step (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (S : Strip u i p L L)
    (M : Bounded u B η z) (hB : 0 < B) (hr : r ∈ Ioc (0:ℝ) 1) (he : r*base i=base i)
    (ht : 0 < t) :
    pdf s t * charge c (rate u i η z-T s t*slope F p L γ r) ≤
      r * (∫ h in Icc (-L) L, loss s c u γ η z F t (r • p h)) +
      pen B (scale B L) L γ s r t := by
  have hL := S.pos
  have hD : 0 < scale B L := div_pos hB hL
  rcases le_or_gt (B*γ) (L*(r*T s t)) with h|h
  · exact (big_cut S M hg hr ht he hF h c).trans
      (le_add_of_nonneg_right (pen_nn hs hB hD hL.le γ r ht))
  have hv : r*T s t ≤ scale B L*γ := by
    rw [scale,div_mul_eq_mul_div,le_div_iff₀ hL,mul_comm _ L]
    exact h.le
  exact (small_cut hs hc hB hD hL.le hg ht (M.rates _) (slope_bound F p hL.le hg hr.1.le) hv).trans
    (le_add_of_nonneg_left (mul_nonneg hr.1.le (integral_nonneg
      fun h => (loss_bounds hg hc s u η z F ht (r • p h)).1)))

theorem chart_int (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (hp : Continuous p) (u η : ℝ) (z : E) (L r : ℝ) :
    Integrable (fun q : ℝ × ℝ => loss s c u γ η z F q.1 (r • p q.2))
      (pos.prod (volume.restrict (Icc (-L) L))) := by
  have hm := (loss_meas hF s c u γ η z).comp
    (show Measurable (fun q : ℝ × ℝ => (q.1,r • p q.2)) by fun_prop)
  refine ((pdf_T_int hs).mul_prod (integrable_const (μ:=volume.restrict (Icc (-L) L))
    (2/γ))).mono' hm.aestronglyMeasurable ?_
  have he : ∀ᵐ t ∂pos, 0 < t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with q hq
  obtain ⟨hn,hb⟩ := loss_bounds hg hc s u η z F hq (r • p q.2)
  rw [Real.norm_of_nonneg hn,mul_comm]
  exact hb

theorem fiber (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (S : Strip u i p L L)
    (M : Bounded u B η z) (hB : 0 < B) (hr : r ∈ Ioc (0:ℝ) 1) (he : r*base i=base i) :
    fee s c (rate u i η z) (slope F p L γ r) ≤
      r * (∫ h in Icc (-L) L, profile s c u γ η z F (r • p h)) +
      part B (scale B L) L γ s r := by
  have hi := chart_int hF hs hg hc S.continuous u η z L r
  obtain ⟨hk,hw⟩ := pen_int hs B (scale B L) L γ r
  have hj := hi.integral_prod_left.const_mul r
  refine (integral_mono_ae (fee_int hs c _ _) (hj.add hk) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact step hF hs hg hc S M hB hr he ht
  rw [integral_add' hj hk,hw,integral_const_mul,← integral_prod _ hi,integral_prod_symm _ hi]
  rfl
end Planar.LB.Patch
