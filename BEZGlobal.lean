import BEYShape
import BDZResult
import BERTests
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v b : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}


theorem aligned (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hal : Aligned K A B H d F) (hp : p∈K) :
    BEY.Tests s (IGM.peak s K F p) (OR.relaxed K F) K p := by
  obtain ⟨X,Y,Z,hm⟩ := BDN.aligned hal hp
  exact BER.tests hs hal.body hal.center hal.square hm

theorem global (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    BAQ.upper m s = BDP.C m s ∧ IGH.lower m s = BDP.C m s ∧
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (BDP.C m s)) := by
  apply BDZ.criterion hs
  intro K F p A B H d hal hp _
  exact BEY.forget (aligned hs hal hp)

theorem bound (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hal : Aligned K A B H d F) (hp : p∈K) :
    IGM.peak s K F p ≤ 2*BDP.C m s*Real.sqrt (OR.relaxed K F) :=
  BDZ.price hs (BEY.forget (aligned hs hal hp))

theorem extremal_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B H d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hp : p∈K) :
    Best s P (BDP.C m s) ↔
      0<OR.relaxed K F ∧ IGH.model s K F p = BDP.C m s ∧
      Spent m s u v P (OR.relaxed K F) ∧ Tendsto (loss s P Q) atTop (𝓝 0) := by
  exact BDZ.extremal_iff hs h hal hb hQ ht (BDZ.positive hs)
    (BEY.forget (aligned hs hal hp))

theorem shape (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B H d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hp : p∈K) (hr : Best s P (BDP.C m s)) :
    BEY.Shape s K p := by
  obtain ⟨he,hm,_⟩ := (extremal_iff hs h hal hb hQ ht hp).mp hr
  exact BEY.extremal hs (BDZ.positive hs) he hal.unit hm (aligned hs hal hp)

end Planar.BEZ
