import BBDUpper
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

/-- Combine a lower bound uniform in the step with upper bounds along arbitrary
positive null sequences to obtain a genuine right limit. -/
theorem limit {F : ℝ → Space n → ℝ}
    (hl : ∀ c : ℝ, c<B → ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (F d))
    (hu : ∀ D : ℕ → ℝ, (∀ j, 0<D j) → Tendsto D atTop (𝓝 0) →
      ∀ c : ℝ, B<c → ∀ᶠ j in atTop, FP.dist s (F (D j))/D j<c) :
    Tendsto (fun d => FP.dist s (F d)/d) (𝓝[>] (0:ℝ)) (𝓝 B) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨b,hc',hb⟩ := exists_between hc
    filter_upwards [hl b hb,eventually_mem_nhdsWithin] with d hd hd'
    exact hc'.trans_le ((le_div_iff₀ (show 0<d from hd')).mpr hd)
  intro c hc
  by_contra h
  obtain ⟨D,hD,hf⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually eventually_mem_nhdsWithin)
  obtain ⟨j,hj⟩ := (hu D (fun j => (hf j).2) (hD.mono_right nhdsWithin_le_nhds) c hc).exists
  exact (hf j).1 hj

end Planar.BBD

