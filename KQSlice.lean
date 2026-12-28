import KQTranslation
import KQAnnulus
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α J A : ℝ} {b u : E → ℝ} {S C : Set E}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance


theorem preimage_dilate (G : E → ℝ) (hC : MeasurableSet C) (hr : 0 < r) :
    (∫ x in (fun x => r • x) ⁻¹' C, G (r • x)) = (r^3)⁻¹*(∫ x in C, G x) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (C.indicator G) r (hR:=hr.le)
  rw [smul_eq_mul,show Module.finrank ℝ E=3 by
    simp [E,Dimension.Space],integral_indicator hC] at h
  have hm : Measurable (fun x : E => r • x) := by fun_prop
  rw [← h,← integral_indicator (hm hC)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [Set.indicator])

def radialCost (G : E → ℝ) (e : E) (b : E → ℝ) (L : ℝ) (q : ℝ × E) :=
  2*q.1^2 * (∫ h in Icc (-L) L, G (q.1 • (q.2+(b q.2-h) • e)))

theorem radialCost_nn (h₀ : ∀ x, 0 ≤ G x) (e : E) (b : E → ℝ) (L : ℝ) (q : ℝ × E) :
    0 ≤ radialCost G e b L q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => h₀ _)

theorem radialCost_measurable (hm : Measurable G) (hb : Continuous b) (e : E) (L : ℝ) :
    StronglyMeasurable (radialCost G e b L) := by
  have hx : Measurable (fun q : (ℝ × E) × ℝ =>
      q.1.1 • (q.1.2+(b q.1.2-q.2) • e)) := by fun_prop
  have hw : StronglyMeasurable (fun q : ℝ × E => 2*q.1^2) :=
    (show Continuous (fun q : ℝ × E => 2*q.1^2) by fun_prop).stronglyMeasurable
  exact hw.mul ((hm.comp hx).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc (-L) L)))

/-- The dimension-three scaling of volume cancels two powers from
the radial density. The remaining singular factor is dr/r. -/
theorem radial_slice (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (hL : 0 < L) (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (hS : MeasurableSet S) (hC : MeasurableSet C) (hu : Measurable u)
    (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, ∀ r ∈ Ioc (0:ℝ) 1,
      r • (p+(b p-h) • e) ∈ annulus C u α r) (hr : r ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun p => radialCost G e b L (r,p)) S ∧
    (∫ p in S, radialCost G e b L (r,p)) ≤
      (2*L*2)*((∫ x in annulus C u α r, G x)/r) := by
  have hm : Measurable (fun x : E => r • x) := by fun_prop
  have hmeas := annulus_measurable hC hu α r
  obtain ⟨hi,hw⟩ := translation_average (integrable_dilate hG hr.1) (fun x => h₀ _)
    hL hb he hS (hm hmeas) hs (fun p hp h hh => hc p hp h hh r hr)
  refine ⟨hi.const_mul (2*r^2),?_⟩
  simp only [radialCost,integral_const_mul]
  rw [preimage_dilate G hmeas hr.1] at hw
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*r^2)).trans_eq ?_
  have hr' := hr.1
  field_simp
  ring

end Planar.JW.Patch

