import NLPair

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NR
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

def Planes (K : ℝ → Set (Space n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : ι → NL.Form n) (a b : ι → ℝ), (∀ i, 0≤b i) ∧
    ∀ t, K t = {p | ∀ i, D i p ≤ a i+b i*t}

end Planar.NR
