import BAQGauge
import BAPChart
import YHBase
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}


def fit (s u v : ℝ) (f : Space n → ℝ) (D : Set (Space n)) (a : ℝ) (x : Space n) (y : ℝ) :=
  BL.shell D ((Real.sqrt (V.errorV s f)*a/(T s y+offsetF s u v f)) • x)
    ((T s y+T (-s) (shift s u v f D))/(T s y+offsetF s u v f))

def chart (s u v : ℝ) (f g : Space n → ℝ) (e : Space n ≃L[ℝ] Space n)
    (o w z : Space n) (y : ℝ) :=
  NJ.center (LT.aff e o '' ((JGTV.scale s u v f * (T s y+offsetF s u v f))⁻¹ • HI.slice g (M f) y))
    (z+(2*OP.alpha s u v (JS.offsetF s u v f) y-1) • w)

def Matches (s u v : ℝ) (f g : Space n → ℝ) (e : Space n ≃L[ℝ] Space n)
    (o w z : Space n) (D : Set (Space n)) (a : ℝ) (x : Space n) :=
  Law s g ∧ BL.mean g=Center.mu n s ∧ M g=M f*Real.exp (shift s u v f D) ∧
    (∀ y, 0<y → -shift s u v f D < y → chart s u v f g e o w z y = fit s u v f D a x y) ∧
    (∀ y, y < -shift s u v f D → HI.slice g (M f) y=∅)

end Planar.BAQ
