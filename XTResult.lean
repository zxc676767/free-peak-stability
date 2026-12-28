import XTSharp
import XTSpread

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

/-- Exact best lower bound for the scalar constraints. -/
theorem isLeast (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hB : 0≤B) :
    IsLeast {a : ℝ | ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧
      (∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤f y) ∧
      (∀ y z : ℝ, 0<y → y<z →
        B*((T s y)⁻¹-(T s z)⁻¹) ≤ f y/w n s y + f z/w n s z) ∧
      (∫ y in Ioi 0, f y) = a} (B*spread n s) := by
  constructor
  · exact ⟨optimum n s B,opt_int hn hs B,(ae_restrict_mem measurableSet_Ioi).mono
      fun _ hy => opt_nonneg n s hB hy,fun _ _ hy hz => opt_feasible n s hB hy (hy.trans hz),
      opt_mass n s B⟩
  rintro _ ⟨f,hi,hp,h,rfl⟩
  have hu := sharp (e:=fun _ => f) (B:=B) hn hs (Eventually.of_forall fun _ => hi)
    (Eventually.of_forall fun _ => hp)
    (fun y z hy hz _ hr => Eventually.of_forall fun _ => hr.le.trans (h y z hy hz))
  exact le_of_forall_lt_imp_le_of_dense fun r hr => (hu r hr).exists.choose_spec

theorem closed_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n)) :
    ∀ r : ℝ, r<B*(2*Real.exp (-cut n s)*T s (cut n s)^n/(n:ℝ)) →
      ∀ᶠ j in atTop, r≤∫ y in Ioi 0, e j y := by
  simpa only [spread_formula hn hs,w,←mul_assoc] using sharp hn hs hi hp h

end Planar.XT
