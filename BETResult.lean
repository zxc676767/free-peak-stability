import BETClip
import BETDecay
import BETMoving

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BET
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

def upper (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (E k : ℝ) :=
  E + 2*(k+|avg K F|+tail K F k)*tail K F k

theorem mean_bound (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B) :
    ∃ M : ℝ, ∀ j, |BBC.M (S j) (A j) (B j)| ≤ M := by
  obtain ⟨M,hM⟩ := (mean_limit hk hi hf h).abs.bddAbove_range
  exact ⟨M,fun j => hM (mem_range_self j)⟩

theorem upper_limit (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B)
    (hk' : 0≤k) :
    Tendsto (fun j => capEnergy (S j) (A j) (B j) k) atTop (𝓝 (upper K F E k)) := by
  have ht := tail_limit hk hi hf h hk'
  have hm := (mean_limit hk hi hf h).abs
  exact h.energy.add ((((hm.const_add k).add ht).const_mul 2).mul ht)

/-- The upper estimate for the clipped energy converges to the original
relaxed energy after taking the moving-base limit. -/
theorem upper_zero (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (E : ℝ) : Tendsto (upper K F E) atTop (𝓝 E) := by
  have ht := tail_zero hk hi hf
  have hu := (((fast hk hi hf).add (((ht.const_add |avg K F|)).mul ht)).const_mul 2).const_add E
  rw [add_zero,mul_zero,add_zero,mul_zero,add_zero] at hu
  apply hu.congr
  intro k
  unfold upper
  ring

end Planar.BET
