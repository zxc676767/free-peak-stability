import JDBudget
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

open Product
variable (P Y E : Type*) [MeasurableSpace P] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each extraction is allowed its own boundary measure, normal field,
reference level sequence, limiting cone and energy. -/
structure Extraction (F e : ℕ → ℝ) (C : ℝ) where
  σ : Measure P
  τ : Measure Y
  [fin : IsFiniteMeasure σ]
  [prob : IsProbabilityMeasure τ]
  idx : ℕ → ℕ
  mono : StrictMono idx
  scales : ∀ j, 0 < e (idx j)
  A : Fields σ τ E
  p : ℕ → C(E,ℝ)
  K : Set (Lp ℝ 1 σ)
  en : ℝ
  geom : A.Inputs p (fun j => Real.sqrt (e (idx j))) K C en
  red : A.Reduction p (fun j => Real.sqrt (e (idx j))) (quotient F e ∘ idx)

variable {P Y E} {F e ε : ℕ → ℝ} {C : ℝ}

namespace Extraction

def Passes (X : Extraction P Y E F e C) : Prop := by
  letI := X.fin
  letI := X.prob
  exact X.A.Tests X.p (fun j => Real.sqrt (e (X.idx j))) C

theorem pass_iff (X : Extraction P Y E F e C) :
    X.Passes ↔ Tendsto (quotient F e ∘ X.idx) atTop (𝓝 C) := by
  letI := X.fin
  letI := X.prob
  exact (X.geom.test_iff X.red).symm

theorem energy (X : Extraction P Y E F e C) (h : X.Passes) : X.en = 1 := by
  letI := X.fin
  letI := X.prob
  exact X.geom.full_energy X.red (X.pass_iff.mp h)

theorem upper (X : Extraction P Y E F e C) {b : ℝ} (hb : C < b) :
    ∀ᶠ j in atTop, quotient F e (X.idx j) < b := by
  letI := X.fin
  letI := X.prob
  exact X.geom.sharp_upper X.red hb

end Extraction

/-- Compactness is needed only along subsequences having strictly
positive deficits. Every subsequence containing a zero deficit already
has a term with quotient zero. -/
def Extractible (P Y E : Type*) [MeasurableSpace P] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F e : ℕ → ℝ) (C : ℝ) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, 0 < e (φ j)) →
    ∃ (X : Extraction P Y E F e C) (ψ : ℕ → ℕ), StrictMono ψ ∧ X.idx = φ ∘ ψ

def EverySubsequence (P Y E : Type*) [MeasurableSpace P] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F e : ℕ → ℝ) (C : ℝ) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, 0 < e (φ j)) →
    ∃ (X : Extraction P Y E F e C) (ψ : ℕ → ℕ), StrictMono ψ ∧ X.idx = φ ∘ ψ ∧ X.Passes

namespace Extractible
variable (H : Extractible P Y E F e C)
include H

theorem upper (he : ∀ j, 0 ≤ e j) (hC : 0 < C) :
    ∀ b > C, ∀ᶠ j in atTop, quotient F e j < b := by
  intro b hb
  apply eventual_subseq
  intro φ hφ
  by_cases h : ∀ j, 0 < e (φ j)
  · obtain ⟨X,ψ,_,hX⟩ := H φ hφ h
    obtain ⟨j,hj⟩ := (X.upper hb).exists
    rw [hX] at hj
    exact ⟨ψ j,hj⟩
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    refine ⟨j,?_⟩
    simpa [quotient,le_antisymm hj (he _)] using (hC.trans hb)

theorem sequence (hp : ∀ᶠ j in atTop, 0 < e j) :
    Tendsto (quotient F e) atTop (𝓝 C) ↔ EverySubsequence P Y E F e C := by
  constructor
  · intro ht φ hφ h
    obtain ⟨X,ψ,hψ,hX⟩ := H φ hφ h
    exact ⟨X,ψ,hψ,hX,X.pass_iff.mpr (ht.comp X.mono.tendsto_atTop)⟩
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    apply eventual_subseq
    intro φ hφ
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    let θ := fun k => φ (k+N)
    have hθ : StrictMono θ := fun _ _ hh => hφ (Nat.add_lt_add_right hh N)
    have hθ' (k) : 0 < e (θ k) := hN _ ((Nat.le_add_left N k).trans (hφ.id_le _))
    obtain ⟨X,ψ,_,hX,hpass⟩ := h θ hθ hθ'
    obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp (X.pass_iff.mp hpass) ε hε).exists
    rw [hX] at hj
    exact ⟨ψ j + N,hj⟩

theorem all (hp : ∀ᶠ j in atTop, 0 < e j) :
    Tendsto (quotient F e) atTop (𝓝 C) ↔ ∀ X : Extraction P Y E F e C, X.Passes := by
  refine ⟨fun ht X => X.pass_iff.mpr (ht.comp X.mono.tendsto_atTop),fun h => ?_⟩
  apply (H.sequence hp).mpr
  intro φ hφ h'
  obtain ⟨X,ψ,hψ,hX⟩ := H φ hφ h'
  exact ⟨X,ψ,hψ,hX,h X⟩

theorem budget_iff (hC : 0 < C) (he : ∀ j, 0 ≤ e j)
    (hε : ∀ j, 0 < ε j) (hcap : ∀ j, e j ≤ ε j)
    (hzero : ∀ j, e j = 0 → F j = 0) :
    Tendsto (quotient F ε) atTop (𝓝 C) ↔
      Tendsto (fun j => e j/ε j) atTop (𝓝 1) ∧
      (∀ X : Extraction P Y E F e C, X.Passes) := by
  rw [budget hC he hε hcap hzero (H.upper he hC)]
  exact and_congr_right fun h => H.all (positive_deficits hε h)

end Extractible
end Planar.JD

