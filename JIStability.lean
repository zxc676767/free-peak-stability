import TSAsymptotic
import VLog

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

theorem linear_best (hn : 0 < n) :
    IsLeast {C : ℝ | ∀ f : Space n → ℝ, Law 0 f →
      TD.dist 0 f ≤ C*((n:ℝ)-mean f)} (TS.best n 0) := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  constructor
  · intro f hf
    simpa only [TS.deficit,mu_log] using (TS.linear hf hn hs).1
  intro C hC
  apply (TS.optimal hn hs one_pos).2
  intro f hf _
  simpa only [TS.deficit,mu_log] using hC f hf

/-- Optimal entropy stability at every dimension and its many-dimensional
asymptotic, together with the local varentropy law for every fixed dimension. -/
theorem stability :
    (∀ n : ℕ, 0 < n → IsLeast {C : ℝ | ∀ f : Space n → ℝ, Law 0 f →
      TD.dist 0 f ≤ C*((n:ℝ)-mean f)} (TS.best n 0)) ∧
    IsEquivalent atTop (fun n : ℕ => TS.best n 0) (fun n : ℕ => Real.sqrt (Real.pi/(8*n))) ∧
    ∀ n : ℕ, 0 < n → IsEquivalent (𝓝[>] (0:ℝ))
      (fun ε => sSup {v : ℝ | ∃ f : Space n → ℝ, Law 0 f ∧
        (n:ℝ) - variance f ≤ ε ∧ TD.dist 0 f = v})
      (fun ε => ((n:ℝ)^n * Real.exp (-(n:ℝ)) / (n.factorial:ℝ)) *
        V.root n ((n-1).factorial * ε)) := by
  refine ⟨fun _ hn => linear_best hn,?_,fun _ hn => V.log_stability hn⟩
  have hs : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*0)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa using (TS.asymptotic (u:=fun _ => 0) tendsto_const_nhds hs).2

end Planar.JI
