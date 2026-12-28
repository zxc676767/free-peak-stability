import PMBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PM
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  {q γ : Ω → ℝ} {N : Ω → Γ} {V : Γ → ℝ} {C R : ℝ} {A B : Set Γ}

theorem Weight.input_int (h : Weight μ q) (hm : AEMeasurable γ μ)
    (hb : ∀ᵐ x ∂μ, |γ x|≤R) : Integrable γ (weighted μ q) := by
  rw [h.integrable]
  simpa only [Real.norm_eq_abs,mul_comm] using
    h.int.bdd_mul' hm.aestronglyMeasurable (c:=R) (by simpa only [Real.norm_eq_abs] using hb)

theorem Weight.mean_bound (h : Weight μ q) (hN : AEMeasurable N μ) (hr : 0≤R)
    (hb : ∀ᵐ x ∂μ, |γ x|≤R) : ∀ᵐ x ∂μ, |mean q hN γ x|≤R := by
  apply h.ae_iff.mp
  exact ae_bdd_condExp_of_ae_bdd (R:=⟨R,hr⟩) (m:=part hN) (h.ae_iff.mpr hb)

theorem Weight.preserve (h : Weight μ q) (hN : AEMeasurable N μ)
    (hm : AEMeasurable γ μ) (hb : ∀ᵐ x ∂μ, |γ x|≤R) (hv : Measurable V)
    (hi : Integrable (fun x => q x*V (N x)) μ) :
    (∫ x, mean q hN γ x * (q x * V (N x)) ∂μ) = ∫ x, γ x * (q x * V (N x)) ∂μ := by
  letI := h.finite
  have hc : Measurable[part hN] (hN.mk N) := measurable_iff_comap_le.mpr le_rfl
  have ht : AEStronglyMeasurable[part hN] (V ∘ N) (weighted μ q) := by
    refine (hv.comp hc).stronglyMeasurable.aestronglyMeasurable.congr ?_
    apply h.ae_iff.mpr
    filter_upwards [hN.ae_eq_mk] with x hx
    simp only [Function.comp_apply,hx]
  have hi' : Integrable (γ * (V ∘ N)) (weighted μ q) := by
    rw [h.integrable]
    have hm' := hi.bdd_mul' hm.aestronglyMeasurable (c:=R) (by simpa only [Real.norm_eq_abs] using hb)
    exact hm'.congr (Eventually.of_forall fun x => by
      simp only [Pi.mul_apply,Function.comp_apply,mul_left_comm])
  have he := integral_congr_ae
    (condExp_mul_of_aestronglyMeasurable_right ht hi' (h.input_int hm hb))
  rw [integral_condExp (part_le hN),h.integral,h.integral] at he
  simpa only [mean,Pi.mul_apply,Function.comp_apply,mul_left_comm] using he.symm

theorem Weight.set_eq [SFinite μ] (h : Weight μ q) (hN : AEMeasurable N μ)
    (hm : AEMeasurable γ μ) (hb : ∀ᵐ x ∂μ, |γ x|≤R) (ha : MeasurableSet A) (a b : ℝ) :
    (∫ x in hN.mk N ⁻¹' A, a*mean q hN γ x+b ∂weighted μ q) =
      ∫ x in N ⁻¹' A, q x*(a*γ x+b) ∂μ := by
  letI := h.finite
  have hs : MeasurableSet[part hN] (hN.mk N ⁻¹' A) := ⟨A,ha,rfl⟩
  have he : (hN.mk N ⁻¹' A) =ᵐ[μ] (N ⁻¹' A) := by
    filter_upwards [hN.ae_eq_mk] with x hx
    change (hN.mk N x∈A)=(N x∈A)
    rw [hx]
  have hi : Integrable (mean q hN γ) (weighted μ q) := integrable_condExp
  have hj := h.input_int hm hb
  rw [← setIntegral_congr_set he,← h.set_integral,
    integral_add (hi.integrableOn.const_mul a) (integrable_const b),
    integral_add (hj.integrableOn.const_mul a) (integrable_const b),
    integral_const_mul,integral_const_mul,mean,setIntegral_condExp (part_le hN) hj hs]

end Planar.PM
