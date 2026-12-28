import LMUpper
import LMShift
import LLOrder
open Asymptotics
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

open ND
variable {s : ℝ}

/-- Quantitative Brunn–Minkowski in every ambient dimension at least
two for homothetic projections onto a hyperplane. -/
theorem quantitative (hn : 0 < n) :
    LK.BMOn (n+1) (LK.InChart LL.Homothetic) (2*LL.coeff n 1) :=
  LL.quantitative zero_lt_one (upper n) (gap hn) (shift n)

theorem global_dist (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    ∃ D > 0, ∀ f : Space (n+1) → ℝ, Law s f → LL.Projected s f →
      FP.dist s f ≤ D*Real.sqrt (V.errorV s f) :=
  LL.global_dist hs zero_lt_one (upper n) (gap hn) (shift n)

theorem global_modulus (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    ∃ D > 0, ∀ ε ≥ 0, LL.modulus n s ε ≤ D*Real.sqrt ε :=
  LL.global_modulus hs zero_lt_one (upper n) (gap hn) (shift n)

theorem sqrt_order (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    LL.modulus n s =Θ[𝓝[>] (0:ℝ)] Real.sqrt :=
  LL.sqrt_order hn hs zero_lt_one (upper n) (gap hn) (shift n)

end Planar.LM
