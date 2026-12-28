import KQBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch

variable {G : E → ℝ} {e : E} {L r α : ℝ} {b u : E → ℝ} {S C : Set E}

theorem exchange_le (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (hC : MeasurableSet C) (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, p+(b p-h) • e ∈ C) :
    Measure.map (exchange e b)
      ((volume.restrict S).prod (volume.restrict (Icc (-L) L))) ≤
      (volume.restrict C).prod (volume.restrict (Icc (-L) L)) := by
  have h := exchange_preserving hb he
  have hsub : S ×ˢ Icc (-L) L ⊆ exchange e b ⁻¹' (C ×ˢ Icc (-L) L) :=
    fun p hp => ⟨hc _ hp.1 _ hp.2,hs _ hp.1⟩
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact (Measure.map_mono (Measure.restrict_mono hsub (le_refl chartVolume))
    h.measurable).trans_eq (h.restrict_preimage (hC.prod measurableSet_Icc)).map_eq

/-- The full joint integral controls the disintegrated one. The
source S may extend across different faces of the target. -/
theorem translation_average (hG : Integrable G) (h₀ : ∀ x, 0 ≤ G x)
    (hL : 0 < L) (hb : Continuous b) (he : ∀ x s, b (x+s • e) = b x-s)
    (_hS : MeasurableSet S) (hC : MeasurableSet C) (hs : ∀ p ∈ S, b p ∈ Icc (-L) L)
    (hc : ∀ p ∈ S, ∀ h ∈ Icc (-L) L, p+(b p-h) • e ∈ C) :
    IntegrableOn (fun p => ∫ h in Icc (-L) L, G (p+(b p-h) • e)) S ∧
    (∫ p in S, ∫ h in Icc (-L) L, G (p+(b p-h) • e)) ≤ 2*L*∫ x in C, G x := by
  let ν := volume.restrict (Icc (-L) L)
  let w : E × ℝ → ℝ := fun q => G q.1
  have hi : Integrable w ((volume.restrict C).prod ν) := by
    simpa only [mul_one] using (hG.integrableOn (s:=C)).mul_prod
      (integrable_const (μ:=ν) (1:ℝ))
  have h := exchange_le hb he hC hs hc
  have hm := (exchange_preserving hb he).measurable
  have hwi := hi.mono_measure h
  have hj := hwi.comp_measurable hm
  refine ⟨hj.integral_prod_left,?_⟩
  have hle := integral_mono_measure h (f:=w) (Eventually.of_forall fun q => h₀ q.1) hi
  rw [integral_map hm.aemeasurable hwi.1] at hle
  refine (integral_prod _ hj).symm.trans_le (hle.trans_eq ((integral_prod _ hi).trans ?_))
  simp only [w,ν,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ L - -L),smul_eq_mul,integral_const_mul]
  ring

end Planar.JW.Patch

