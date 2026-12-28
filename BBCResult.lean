import BBCClip
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


/-- Truncation costs at most twice the total tail times the sum of the
cutoff, absolute mean and total tail. All quantities use the same base
body; no regularity or common fan is assumed. -/
theorem truncate (hk : PR.Solid K) (hz : 0∈K) (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0<k) :
    ∃ C E U V W : Set (Space (m+2)), PR.Solid C ∧ PR.Solid E ∧ PR.Solid U ∧ PR.Solid V ∧
      PR.Solid W ∧
      (∀ p, supVal U p - supVal V p =
        max (min (supVal B p - supVal A p) (k*supVal K p)) (-(k*supVal K p))) ∧
      (∀ p, supVal C p - supVal E p = max (supVal B p - supVal A p - k*supVal K p) 0) ∧
      (∀ p, supVal U p - supVal W p = max (supVal A p - supVal B p - k*supVal K p) 0) ∧
      0 ≤ M K E C ∧ 0 ≤ M K W U ∧
      M K V U = M K A B - M K E C + M K W U ∧
      Q K V U ≤ Q K A B + 2*(k + |M K A B| + (M K E C+M K W U))*(M K E C+M K W U) := by
  obtain ⟨C,E,U,V,W,hc,he,hu,hv,hw,hf,hp,hn,h₁,h₂,hm,hq⟩ := clip hk hz ha hb ht
  refine ⟨C,E,U,V,W,hc,he,hu,hv,hw,hf,hp,hn,h₁,h₂,hm,hq.trans ?_⟩
  have ht₁ := mul_le_mul_of_nonneg_right (neg_le_abs (M K A B)) h₁
  have ht₂ := mul_le_mul_of_nonneg_right (le_abs_self (M K A B)) h₂
  linarith only [ht₁,ht₂,mul_nonneg h₁ h₂]

end Planar.BBC