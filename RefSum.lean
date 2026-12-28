import RefSplit

/-! Raw second moment for the sum of two independent real variables. -/
noncomputable section
open MeasureTheory
namespace Planar.Ref
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem second_add (hx : Integrable X μ) (hy : Integrable Y ν)
    (hx₂ : Integrable (fun x => X x ^ 2) μ)
    (hy₂ : Integrable (fun y => Y y ^ 2) ν) :
    Integrable (fun z => (Y z.2 + X z.1)^2) (μ.prod ν) ∧
    (∫ z, (Y z.2 + X z.1)^2 ∂μ.prod ν) =
    (∫ y, Y y ^ 2 ∂ν) + 2 * ((∫ x, X x ∂μ) * (∫ y, Y y ∂ν)) + (∫ x, X x ^ 2 ∂μ) := by
  have h : (fun z : Ω × Ω' => (Y z.2 + X z.1)^2) =
      (fun z => 1 * Y z.2 ^ 2 + 2 * (X z.1 * Y z.2) + X z.1 ^ 2 * 1) := by
    ext z; ring
  rw [h]
  have ha := (integrable_const (μ:=μ) (1:ℝ)).mul_prod hy₂
  have hb := (hx.mul_prod hy).const_mul 2
  have hc := hx₂.mul_prod (integrable_const (μ:=ν) (1:ℝ))
  refine ⟨(ha.add hb).add hc,?_⟩
  have hab : Integrable (fun z => 1*Y z.2^2 + 2 * (X z.1 * Y z.2)) (μ.prod ν) := ha.add hb
  rw [integral_add hab hc,integral_add ha hb,integral_const_mul (2:ℝ),
    integral_prod_mul (fun _ => 1) (fun y => Y y ^ 2),integral_prod_mul X Y,
    integral_prod_mul (fun x => X x ^ 2) (fun _ => 1)]
  simp

end Planar.Ref
