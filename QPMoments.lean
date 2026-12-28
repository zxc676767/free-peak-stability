import QPBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


omit [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
theorem Moments.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Moments μ U v a) (g : Moments ν W w b) :
    Moments (μ.prod ν) (fun z => U z.1 + W z.2) (v+w) (a+b) := by
  have h₁ := h.pull (mp_fst μ ν)
  have h₂ := g.pull (mp_snd μ ν)
  simp only [Function.comp_def] at h₁ h₂
  have e₂ : (fun z : X × Y => (U z.1 + W z.2)^2) =
      fun z => U z.1 ^ 2 + W z.2 ^ 2 + 2*(U z.1 * W z.2) := by ext;ring
  have e₃ : (fun z : X × Y => (U z.1 + W z.2)^3) =
      fun z => U z.1 ^ 3 + W z.2 ^ 3 + 3*(U z.1 ^ 2 * W z.2) + 3*(U z.1 * W z.2 ^ 2) := by ext;ring
  have i₂ := (h.one.mul_prod g.one).const_mul (2:ℝ)
  have i₃ := (h.two.mul_prod g.one).const_mul (3:ℝ)
  have j₃ := (h.one.mul_prod g.two).const_mul (3:ℝ)
  refine ⟨h₁.meas.add h₂.meas,h₁.one.add h₂.one,?_,?_,?_,?_,?_⟩
  · rw [e₂];exact (h₁.two.add h₂.two).add i₂
  · rw [e₃];exact ((h₁.three.add h₂.three).add i₃).add j₃
  · rw [integral_add h₁.one h₂.one,h₁.mean,h₂.mean,add_zero]
  · erw [e₂,integral_add (h₁.two.add h₂.two) i₂,integral_add h₁.two h₂.two,
      h₁.variance,h₂.variance,integral_const_mul,integral_prod_mul,h.mean]
    ring
  · erw [e₃,integral_add ((h₁.three.add h₂.three).add i₃) j₃,integral_add (h₁.three.add h₂.three) i₃,
      integral_add h₁.three h₂.three,h₁.third,h₂.third,integral_const_mul,
      integral_const_mul,integral_prod_mul (fun x => U x ^ 2) W,integral_prod_mul U (fun x => W x ^ 2),
      h.mean,g.mean]
    ring

end Planar.QP
