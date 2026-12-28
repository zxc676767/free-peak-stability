import OXRead
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OX
open Dimension NI ND NP NJ OQ ON Ref OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {s E u v τ η : ℝ} {g : Dir (m+2) → ℝ} {δ : ℕ → ℝ}
  {R : ℕ → Trial m} {F : Space (m+2) → ℝ}


/-- One sequence of true densities realizes both the energy and the
support velocity, for every moving pair of positive heights. The
section normalization is by the explicit scale T+2τ. -/
theorem joint {d : ℕ → ℝ} (h : OP.Aligned K S T H δ g)
    (hη : ∀ j, d j∈Ioo (0:ℝ) 1) (h₀ : Tendsto d atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) {L : ℕ → ℝ} (hL : ∀ j, 0<L j) :
    ∃ (R : ℕ → Trial m) (τ : ℕ → ℝ) (G : ℕ → Space (m+2) → ℝ),
      Recovery K 0 2 g (relaxed K g) d R ∧
      (∀ j, τ j∈Ioo (0:ℝ) (L j)) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0,
        level (G j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
          τ j • ((2:ℝ) • (R j).B)) ∧
      Tendsto (fun j => Q (OQ.mid (R j).A (R j).B) (R j).A (R j).B/(d j)^2)
        atTop (𝓝 (relaxed K g)) ∧
      Tendsto (fun j => V.errorV s (G j)/(τ j*d j)^2) atTop (𝓝 (relaxed K g)) ∧
      ∀ a b t : ℕ → ℝ, (∀ j, 0<a j) → (∀ j, a j<b j) → (∀ j, t j∈Ioo (0:ℝ) 1) →
        Tendsto (fun j => error 2 (ON.segment (R j).A (R j).B (t j))
          (sectionAt s (τ j) (b j) (G j)) (sectionAt s (τ j) (a j) (G j)) 0
          (τ j*separation s (τ j) (a j) (b j)*d j) g) atTop (𝓝 0) := by
  obtain ⟨P,l,G,hP,hl,hl',hG,hv⟩ := OU.realize_diagonal h hη h₀ hs hL
  exact ⟨P,l,G,hP,hl,hl',hG,OU.midpoint_energy hP,hv,readout hP
    (hG.mono fun j hj => ⟨(hl j).1,hj.2⟩)⟩

end Planar.OX
