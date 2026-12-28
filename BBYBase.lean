import IDEOpt
import ICZFee
import ICZQuantile
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def plus (n : ℕ) (r t x : ℝ) :=
  let a := min 1 (x/t)
  max (r-x) 0 + (t*((n:ℝ)-1)/n-x) + (x*a^(n-1) - t*((n:ℝ)-1)/n*a^n)

def minus (n : ℕ) (r t x : ℝ) :=
  let a := min 1 (x/t)
  max (x-r) 0 + (x*a^(n-1) - t*((n:ℝ)-1)/n*a^n)

def Pays (n : ℕ) (s r t : ℝ) : Prop :=
  IntegrableOn (fun y => w n s y*plus n r t (T s y)⁻¹) (Ioi (0:ℝ)) ∧
  IntegrableOn (fun y => w n s y*minus n r t (T s y)⁻¹) (Ioi (0:ℝ)) ∧
  (∫ y in Ioi (0:ℝ), w n s y*plus n r t (T s y)⁻¹) =
    FG.J n s 0 * IDE.score n s 0 1 1 / 2 ∧
  (∫ y in Ioi (0:ℝ), w n s y*minus n r t (T s y)⁻¹) =
    FG.J n s 0 * IDE.score n s 0 1 1 / 2

end Planar.BBY
