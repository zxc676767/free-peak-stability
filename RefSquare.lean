import RefBase

/-! Translation of an arbitrary finite second moment. -/
noncomputable section
open MeasureTheory
namespace Planar.Ref
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem square_center (hx : Integrable X μ) (h₂ : Integrable (fun x => X x ^ 2) μ)
    (d : ℝ) : Integrable (fun x => (X x-d)^2) μ ∧
    (∫ x, (X x-d)^2 ∂μ) = (∫ x, X x ^ 2 ∂μ) - (2*d) * (∫ x, X x ∂μ) + d^2 := by
  have he : (fun x => (X x-d)^2) = (fun x => X x ^ 2 - (2*d)*X x + d^2) := by
    ext x; ring
  rw [he]
  have hm : Integrable (fun x => X x ^ 2 - (2*d)*X x) μ := h₂.sub (hx.const_mul _)
  refine ⟨hm.add (integrable_const _),?_⟩
  rw [integral_add hm (integrable_const _),integral_sub h₂ (hx.const_mul _),
    integral_const_mul, integral_const]
  simp

theorem var_eq (hx : Integrable X μ) (h₂ : Integrable (fun x => X x ^ 2) μ) :
    (∫ x, (X x - ∫ z, X z ∂μ)^2 ∂μ) =
      (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ)^2 := by
  rw [(square_center hx h₂ _).2]
  ring

end Planar.Ref
