import Z8LBridge
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9S
open ND Dimension Z8L Z8E
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t b m w : ℝ}
  {P Q : Measure ℝ} {ν ρ : Measure (ℝ × ℝ)} {h : ℝ → ℝ}


def law (f : Space n → ℝ) (b : ℝ) := (sampling f).map (scaled f b)
def smooth (P : Measure ℝ) (w : ℝ) :=
  (P.prod CX.noise).map (fun z => z.1+w*z.2)

def Bounded (h : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ x, |h x| ≤ C

def Correction (P Q : Measure ℝ) (w m : ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ h : ℝ → ℝ, Measurable h → Bounded h →
    m*(∫ z, h (-z.1)-h (-z.2) ∂ν) = ((∫ x, h x ∂Q)-(∫ x, h x ∂P))/w

def Covar (P Q : Measure ℝ) (w : ℝ) (ρ : Measure (ℝ × ℝ)) : Prop :=
  ∀ h : ℝ → ℝ, Measurable h → Bounded h →
    (∫ z, h z.2-h z.1 ∂ρ) =
      ((∫ x, h x ∂Q)-(∫ x, h x ∂P))/w - (∫ x, x*h x ∂P)

structure Marginals (P Q : Measure ℝ) (b w m : ℝ) (ν ρ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  order : ∀ᵐ z ∂ν, z.1 ≤ z.2
  pos : 0 < m
  correction : Correction P Q w m ν
  finite : IsFiniteMeasure ρ
  pair : Ordered ρ Prod.fst Prod.snd (1-b)
  covar : Covar P Q w ρ

end Planar.Z9S