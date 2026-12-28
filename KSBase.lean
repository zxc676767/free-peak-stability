import KNResult
import KRResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def GlobalBound : Prop :=
  ∀ B>0, ∀ a<6*Warp.V*numerator, ∀ᶠ γ in 𝓝[>] (0:ℝ),
    ∀ (η : ℝ) (z : E) (F : Set E), Bounded B η z → PR.Solid F → 0∈F →
      Integrable (Function.uncurry (loss γ η z F)) (pos.prod volume) →
      a ≤ ∫ t, (∫ x, loss γ η z F t x) ∂pos

end Planar.JW.Patch
