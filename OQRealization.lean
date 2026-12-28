import OQEnvelope

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

/-- At a fixed step an arbitrary ON.segment can be tested by finite
outer approximants preserving energy and radial support error. -/
theorem FiniteTest.general (hx : PR.Solid X) (hw : Good k f) (h : FiniteTest X z k f E)
    {c : ℝ} (hc : c<E) :
    ∃ ε>0, ∀ A B : Set (Space (m+2)), PR.Solid A → PR.Solid B →
      ∀ a∈Ioo (0:ℝ) ε, ∀ t∈Ioo (0:ℝ) 1, z∈interior (ON.segment A B t) →
      hausdorffDist X A<ε → hausdorffDist X B<ε →
      error k (ON.segment A B t) A B z a f<ε → c≤energy A B a t := by
  obtain ⟨ε,he,hb⟩ := h c hc
  refine ⟨ε,he,?_⟩
  intro A B ha hb' a ha' t ht hz hA hB hl
  obtain ⟨U,hu,hU⟩ := sequence ha
  obtain ⟨V,hv,hV⟩ := sequence hb'
  have h₁ := fun j => (hu j).1
  have h₂ := fun j => (hv j).1
  have ht' := Ioo_subset_Icc_self ht
  have hm := hU.mix hV ha hb' h₁ h₂ ht'
  have hu' := stable ha hb' ht'
  have hv' := fun j => stable (h₁ j) (h₂ j) ht'
  have hi := centers hu' hz hv' hm
  have hh := loss_limit hu' ha hb' hv' h₁ h₂ hm hU hV hz hw a
  refine ge_of_tendsto (along ha hb' h₁ h₂ hU hV a ht') ?_
  filter_upwards [hi,hU.move ha hx hA,hV.move hb' hx hB,hh.eventually_lt_const hl] with j hj h₃ h₄ h₅
  obtain ⟨G⟩ := data_exists (h₁ j) (h₂ j) (hu j).2.1 (hv j).2.1
  rw [←data_energy G a ht]
  exact hb _ _ G _ ha' _ ht hj h₃ h₄ h₅

end Planar.OQ
