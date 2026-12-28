import LUCompare
import LSNormalize
import LTResult
import JSNonflat
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}


/-- All positive Euclidean dimensions. No restriction on projected
shapes and no external stability inequality. -/
theorem quantitative (hn : 0<n) : JS.QuantitativeBM n :=
  LT.qbm hn (LS.normalize hn) (compare n)

theorem midpoint (hn : 0<n) :
    ∃ K > 0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
    volume.real A=1 → volume.real B=1 →
      ∃ w, HG.delta (BL.shell A w 1) B ≤ K*Real.sqrt (volume.real (JS.mix A B (1/2))-1) :=
  quantitative hn

theorem global_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ K > 0, ∀ f : Space n → ℝ, Law s f → FP.dist s f ≤ K*Real.sqrt (V.errorV s f) :=
  JS.global_dist hn hs (quantitative hn)

theorem global_modulus (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ K > 0, ∀ ε ≥ 0, FP.modulus n s ε ≤ K*Real.sqrt ε :=
  JS.global_modulus hn hs (quantitative hn)

/-- Matching upper and lower exponents over the entire density class. -/
theorem sqrt_order (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) :
    FP.modulus n s =Θ[𝓝[>] (0:ℝ)] Real.sqrt :=
  JS.sqrt_order hn hs (quantitative (by omega))

end Planar.LU
