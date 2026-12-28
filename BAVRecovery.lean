import BAVBudget
import BAVEnergy
import BAVWindow

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m : ℕ} {s ε η : ℝ}

theorem exact_budget (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (hle : ε<η) :
    0<energy m ε η ∧ ∃ (f : ℝ → Space (m+2) → ℝ) (d : ℝ → ℝ),
      Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f ∧
      Tendsto (fun t => V.errorV s (f t)/t^2) (𝓝[>] 0) (𝓝 (energy m ε η)) ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV s (f (d b))=b) ∧
      Tendsto (fun b => d b/Real.sqrt b) (𝓝[>] 0) (𝓝 (1/Real.sqrt (energy m ε η))) := by
  have hn : 1<m+2 := by omega
  have hk := cut_solid hn hε
  have hp := cut_solid hn hη
  obtain ⟨f,hf,ht⟩ := marked_laws hs hk hp (mark_mem hn hε)
  rw [energy_eq m hε hη hle.le] at ht
  have he := energy_pos m hε hle
  obtain ⟨d,hd⟩ := invert he (continuous_error hs hk hp hf) ht
  exact ⟨he,f,d,hf,ht,hd⟩

end Planar.BAV
