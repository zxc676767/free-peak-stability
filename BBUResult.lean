import BBUUpper
import BBYStrict
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open ND BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

variable {F : ℝ → Space n → ℝ} {D : ℕ → ℝ}

variable {m : ℕ}

theorem distance (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
    ∀ f, Realizes s (cut n ε) (cut n η) (mark n ε) f →
      Tendsto (fun d => FP.dist s (f d)/d) (𝓝[>] 0)
        (𝓝 (BBX.marked n s ε η/(2*volume.real (cut n ε)))) := by
  cases n with
  | zero => omega
  | succ n =>
    filter_upwards [BBW.survival hn hs,eventually_mem_nhdsWithin] with ε h hε
    intro η hη he f hf
    exact BBD.limit ((h η hη he).2 f hf)
      (fun D hd hD => upper hs hn ⟨hε,he.trans hη.2⟩ hη he hf hd hD)

theorem separation (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
    ∃ (f : ℝ → Space (m+2) → ℝ) (d : ℝ → ℝ) (γ : ℝ), 0<γ ∧
      Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun b => FP.dist s (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (BBX.boundaryCoeff (m+2) s ε)) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV s (f (d b))=b ∧
        BBX.interiorCoeff (m+2) s ε * Real.sqrt b < FP.dist s (f (d b)) ∧
        FP.dist s (f (d b))+γ*Real.sqrt b < FP.modulus (m+2) s b) := by
  filter_upwards [BBY.separation hs,distance (show 1<m+2 by omega) hs] with ε h h'
  exact fun η hη he => h η hη he (h' η hη he)

end Planar.BBU
