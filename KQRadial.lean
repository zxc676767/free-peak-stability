import KQSlice
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α J A : ℝ} {b u : E → ℝ} {S C : Set E}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance


/-- Integrability from the annular estimate. No pointwise bound on G
and no finite measure assumption on the source chart are needed. -/
theorem radial_integrable (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (hm : Measurable G) (hL : 0 < L) (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (hS : MeasurableSet S) (hC : MeasurableSet C) (hu : Measurable u)
    (hα : 0 < α) (ha : α < 1) (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, ∀ r ∈ Ioc (0:ℝ) 1,
      r • (p+(b p-h) • e) ∈ annulus C u α r) :
    Integrable (radialCost G e b L) (unit.prod (volume.restrict S)) := by
  have hi : Integrable (fun r => (∫ x in annulus C u α r, G x)/r) unit :=
    (annulus_average hG h₀ hC hu hα ha).1
  have h := radialCost_measurable hm hb e L
  rw [integrable_prod_iff h.aestronglyMeasurable]
  refine ⟨unit_mem.mono fun r hr => (radial_slice hG h₀ hL hb he hS hC hu hs hc hr).1,
    (hi.const_mul (2*L*2)).mono' h.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [unit_mem] with r hr
  have hp : 0 ≤ ∫ p in S, radialCost G e b L (r,p) :=
    integral_nonneg fun p => radialCost_nn h₀ e b L (r,p)
  simp only [Real.norm_eq_abs,abs_of_nonneg (radialCost_nn h₀ e b L _),abs_of_nonneg hp]
  exact (radial_slice hG h₀ hL hb he hS hC hu hs hc hr).2

/-- Joint chart estimate before inserting any pointwise lower bound. -/
theorem radial_fubini (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (hm : Measurable G) (hL : 0 < L) (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (hS : MeasurableSet S) (hC : MeasurableSet C) (hu : Measurable u)
    (hα : 0 < α) (ha : α < 1) (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, ∀ r ∈ Ioc (0:ℝ) 1,
      r • (p+(b p-h) • e) ∈ annulus C u α r) :
    IntegrableOn (fun p => ∫ r, radialCost G e b L (r,p) ∂unit) S ∧
    (∫ p in S, ∫ r, radialCost G e b L (r,p) ∂unit) ≤
      2*L*(2*((1-α)/α))*(∫ x in C, G x) := by
  have hi := radial_integrable hG h₀ hm hL hb he hS hC hu hα ha hs hc
  obtain ⟨hi',hl⟩ := annulus_average hG h₀ hC hu hα ha
  have hk : Integrable (fun r => (∫ x in annulus C u α r, G x)/r) unit := hi'
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (hk.const_mul (2*L*2))
    (unit_mem.mono fun r hr => (radial_slice hG h₀ hL hb he hS hC hu hs hc hr).2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*L*2)).trans_eq ?_
  ring

theorem radial_average (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (hm : Measurable G) (_hA : ∀ x, G x ≤ A) (hL : 0 < L) (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (hS : MeasurableSet S) (hf : volume S ≠ ∞) (hC : MeasurableSet C) (hu : Measurable u)
    (hα : 0 < α) (ha : α < 1) (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, ∀ r ∈ Ioc (0:ℝ) 1,
      r • (p+(b p-h) • e) ∈ annulus C u α r)
    (hJ : ∀ p ∈ S, J ≤ ∫ r, 2*r^2 * (∫ h in Icc (-L) L, G (r • (p+(b p-h) • e))) ∂unit) :
    J*volume.real S ≤ 2*L*(2*((1-α)/α))*(∫ x in C, G x) := by
  obtain ⟨hi,hl⟩ := radial_fubini hG h₀ hm hL hb he hS hC hu hα ha hs hc
  have hj : IntegrableOn (fun _ => J) S :=
    integrableOn_const.mpr (Or.inr hf.lt_top)
  rw [mul_comm J,← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on hj hi hS hJ).trans hl

end Planar.JW.Patch

