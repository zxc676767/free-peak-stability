import OPBase
import Mathlib.MeasureTheory.Function.FactorsThrough
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}

open NJ
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}

/-- A fiberwise identity on a single full measure set suffices, even for
a singular measurable normal map. The proof uses Lusin separation. -/
theorem measurable_factor {P : Ω → Dual n} {g : Ω → ℝ}
    (hp : AEMeasurable P μ) (hg : AEMeasurable g μ)
    (hs : ∃ s : Set Ω, (∀ᵐ x ∂μ, x∈s) ∧ ∀ x∈s, ∀ y∈s, P x=P y → g x=g y) :
    ∃ u : Dual n → ℝ, Measurable u ∧ (∀ᵐ x ∂μ, u (P x)=g x) := by
  obtain ⟨s,hs,he⟩ := hs
  let T := {x | x∈s ∧ P x=hp.mk P x ∧ g x=hg.mk g x}
  have ht : ∀ᵐ x ∂μ, x∈T := hs.and (hp.ae_eq_mk.and hg.ae_eq_mk)
  have hn : μ Tᶜ = 0 := ht
  let S := (toMeasurable μ Tᶜ)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have ha : ∀ᵐ x ∂μ, x∈S := by rw [ae_iff];simpa [S] using hn
  have hi : S ⊆ T := compl_subset_comm.mp (subset_toMeasurable μ Tᶜ)
  let f : S → Dual n := fun x => hp.mk P x
  let w : S → ℝ := fun x => hg.mk g x
  have hw : Measurable[(inferInstance : MeasurableSpace (Dual n)).comap f] w := by
    intro E hE
    let A := S ∩ (hg.mk g) ⁻¹' E
    let B := S ∩ (hg.mk g) ⁻¹' Eᶜ
    have hA : MeasurableSet A := hS.inter (hg.measurable_mk hE)
    have hB : MeasurableSet B := hS.inter (hg.measurable_mk hE.compl)
    have hd : Disjoint (hp.mk P '' A) (hp.mk P '' B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
      obtain ⟨hx',hx₁,hx₂⟩ := hi hx.1
      obtain ⟨hy',hy₁,hy₂⟩ := hi hy.1
      have hxy : hg.mk g x = hg.mk g y :=
        hx₂.symm.trans ((he x hx' y hy' (by rw [hx₁,hy₁,hyx])).trans hy₂)
      exact hy.2 (show hg.mk g y ∈ E by rw [← hxy];exact hx.2)
    obtain ⟨U,hU,hD,hu⟩ := (hA.analyticSet_image hp.measurable_mk).measurablySeparable
      (hB.analyticSet_image hp.measurable_mk) hd
    refine ⟨U,hu,?_⟩
    ext x
    constructor
    · intro hx
      by_contra hh
      exact Set.disjoint_left.mp hD ⟨x,⟨x.2,hh⟩,rfl⟩ hx
    intro hx
    exact hU ⟨x,⟨x.2,hx⟩,rfl⟩
  obtain ⟨u,hu,hu'⟩ := hw.exists_eq_measurable_comp
  refine ⟨u,hu,?_⟩
  filter_upwards [ha] with x hx
  rw [(hi hx).2.1,(hi hx).2.2]
  exact (congrFun hu' ⟨x,hx⟩).symm

end Planar.OP
