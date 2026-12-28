import ONJet

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B W : Set (Space n)}

open Polynomial
variable {P : ℕ → Polynomial ℝ} {Q : Polynomial ℝ} {S : Set ℝ}

/-- Pointwise bounds on any infinite sample set suffice. The bound may
depend on the sample point. -/
theorem extract (hs : S.Infinite) (hl : Limited P S) (hd : ∀ j, (P j).natDegree≤n) :
    ∃ (φ : ℕ → ℕ) (Q : Polynomial ℝ), StrictMono φ ∧ Q.natDegree≤n ∧ Jet (P ∘ φ) Q := by
  induction n generalizing P S with
  | zero =>
    obtain ⟨a,ha⟩ := hs.nonempty
    obtain ⟨b,φ,hφ,hb⟩ := hl.scalar ha
    have he (j : ℕ) : P (φ j)=C ((P (φ j)).eval a) := by
      rw [eq_C_of_natDegree_le_zero (hd _),eval_C]
    refine ⟨φ,C b,hφ,by simp,?_⟩
    intro x t ht
    rw [show P ∘ φ=fun j => C ((P (φ j)).eval a) from funext he]
    simp only [eval_C,derivative_C,map_zero,eval_zero]
    exact ⟨hb,tendsto_const_nhds,tendsto_const_nhds⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hs.nonempty
    obtain ⟨b,φ,hφ,hb⟩ := hl.scalar ha
    have h₀ (j : ℕ) : (P (φ j) /ₘ (X-C a)).natDegree≤n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      have := hd (φ j)
      omega
    obtain ⟨ψ,Q,hψ,hQ,hj⟩ := ih (hs.diff (finite_singleton a)) (hl.next ha φ) h₀
    refine ⟨φ ∘ ψ,step a b Q,hφ.comp hψ,step_degree hQ ..,?_⟩
    have hh := hj.step_limit a (hb.comp hψ.tendsto_atTop)
    simpa only [Function.comp_def,restore] using hh

end Planar.ON
