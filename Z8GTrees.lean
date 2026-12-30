import Z8GLeaves
import Z8GCheck

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

open Z8D QC
variable {x X j J l K : ℝ}

/-- An exact box cover. Constructors allow any valid split point and axis. -/
inductive CoverPos : ℝ → ℝ → ℝ → ℝ → Prop
  | leaf {x X l K : ℝ} : posLeaf x X l K → CoverPos x X l K
  | splitP {x X l K t : ℝ} : CoverPos x t l K → CoverPos t X l K → CoverPos x X l K
  | splitK {x X l K t : ℝ} : CoverPos x X l t → CoverPos x X t K → CoverPos x X l K

inductive CoverNeg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | leaf {x X l K j J : ℝ} : negLeaf x X l K j J → CoverNeg x X l K j J
  | splitP {x X l K j J t : ℝ} :
      CoverNeg x t l K j J → CoverNeg t X l K j J → CoverNeg x X l K j J
  | splitK {x X l K j J t : ℝ} :
      CoverNeg x X l t j J → CoverNeg x X t K j J → CoverNeg x X l K j J
  | splitU {x X l K j J t : ℝ} :
      CoverNeg x X l K j t → CoverNeg x X l K t J → CoverNeg x X l K j J

theorem CoverPos.sound (f : CoverPos x X l K) (hp : p ∈ Icc x X) (hk : k ∈ Icc l K)
    (h : positive p q C y k) : p+C*k/stretch k - Phi (k+y*stretch k) < bound k := by
  induction f with
  | leaf g => exact g.sound hp hk h
  | @splitP _ _ _ _ t _ _ ih₁ ih₂ =>
    rcases le_total p t with e|e
    · exact ih₁ ⟨hp.1,e⟩ hk
    exact ih₂ ⟨e,hp.2⟩ hk
  | @splitK _ _ _ _ t _ _ ih₁ ih₂ =>
    rcases le_total k t with e|e
    · exact ih₁ hp ⟨hk.1,e⟩
    exact ih₂ hp ⟨e,hk.2⟩

theorem CoverNeg.sound (f : CoverNeg x X l K j J) (hp : p ∈ Icc x X) (hk : k ∈ Icc l K)
    (hu : u ∈ Icc j J) (h : negative p q C u k) :
    p+C*k/stretch k - Phi (k+(-u)*stretch k) < bound k := by
  induction f with
  | leaf g => exact g.sound hp hk hu h
  | @splitP _ _ _ _ _ _ t _ _ ih₁ ih₂ =>
    rcases le_total p t with e|e
    · exact ih₁ ⟨hp.1,e⟩ hk hu
    exact ih₂ ⟨e,hp.2⟩ hk hu
  | @splitK _ _ _ _ _ _ t _ _ ih₁ ih₂ =>
    rcases le_total k t with e|e
    · exact ih₁ hp ⟨hk.1,e⟩ hu
    exact ih₂ hp ⟨e,hk.2⟩ hu
  | @splitU _ _ _ _ _ _ t _ _ ih₁ ih₂ =>
    rcases le_total u t with e|e
    · exact ih₁ hp hk ⟨hu.1,e⟩
    exact ih₂ hp hk ⟨e,hu.2⟩

theorem check_of_trees (P : CoverPos 0 1 0 (5/6))
    (N : CoverNeg 0 (16/25) 0 (5/6) 0 3) : Z8F.Check := by
  apply check_of_valid
  constructor
  · intro p q C y k h
    obtain ⟨hp,hq,he,_,_,hk,_⟩ := id h
    exact P.sound ⟨hp.le,by linarith⟩ hk h
  intro p q C u k h
  obtain ⟨hp,hp',_,_,_,_,hk,_,hu,_⟩ := id h
  exact N.sound ⟨hp.le,hp'.le⟩ hk ⟨hu.1.le,hu.2⟩ h

#print axioms both
#print axioms check_of_trees
end Planar.Z8G
