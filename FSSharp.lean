import FSFit
import FSMod

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

/-- The permitted input peaks can form any nonempty subset of (0,∞). -/
theorem sharp (hs : 0 < 1+s) {P : ℝ → Prop} (hP : ∃ m, 0 < m ∧ P m) :
    Tendsto (fun ε => modulus s ε P / ε) (𝓝[>] 0) (𝓝 ((1+s)/2)) :=
  limit_of_upper hs (upper hs) hP

/-- Sharp free-peak modulus on the full one-dimensional class. -/
theorem free_peak (hs : 0 < 1+s) :
    Tendsto (fun ε => FP.modulus 1 s ε / ε) (𝓝[>] 0) (𝓝 ((1+s)/2)) := by
  simpa only [modulus_true] using sharp hs (P:=fun _ => True) ⟨1,one_pos,trivial⟩

theorem log_free_peak :
    Tendsto (fun ε => FP.modulus 1 0 ε / ε) (𝓝[>] 0) (𝓝 (1/2)) := by
  simpa using free_peak (s:=0) (by norm_num)

theorem best_constant (hs : 0 < 1+s) (hm : 0 < m) (ha : a < (1+s)/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space 1 → ℝ, Law s f ∧ M f = m ∧
      V.errorV s f = ε ∧ a * ε < FP.dist s f := by
  filter_upwards [witness hs hm ha,self_mem_nhdsWithin] with ε hw he
  obtain ⟨f,hf,hM,hE,ht⟩ := hw
  exact ⟨f,hf,hM,hE,(lt_div_iff₀ he).mp ht⟩

end Planar.FS
