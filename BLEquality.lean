import BPBase
import BLLower
import BLIdentify
import PRPeakLevel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

theorem low_geometric_iff (hf : Law s f) (ha : 0 < a) (hsa : s*a < 1) :
    ProfileOf f (BP.low s a) ↔ PR.Model (level f) (Ici 0) (BP.low s a) := by
  rw [low_geometry hf ha hsa]
  refine ⟨PR.Model.peak hf ((T_continuous s).min continuous_const)
    (fun _ _ h => min_le_min ((T_strict s).monotone h) le_rfl) ?_,?_⟩
  · simpa [BP.low,T_zero] using ha.le
  rintro ⟨z,H,hH,hz,he⟩
  exact ⟨z,H,hH,hz,fun t ht => he t (show 0 ≤ t from le_of_lt ht)⟩

/-- The same criterion for the variance and for each strictly convex
test of Y and Z. Closed levels include the plateau at t=0. -/
theorem complete_equality (hf : Law s f) (hl : Law s l) (hu : Law s u)
    (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : 0 < a) (hsa : s*a < 1) (hc : 0 < c)
    (h₁ : ProfileOf l (BP.low s a)) (h₂ : ProfileOf u (high s c))
    (e₁ : mean l = mean f) (e₂ : mean f = mean u) :
    Comparison l f (PR.Model (level f) (Ici 0) (BP.low s a)) ∧
    Comparison f u (PR.Model (level f) (Ici 0) (high s c)) ∧
    (variance f = variance l ↔ infoLaw f = infoLaw l) ∧
    (variance f = variance u ↔ infoLaw f = infoLaw u) := by
  have h₃ := lower hl hf hn hs ha h₁ e₁
  have h₄ := upper hf hu hn hs hc h₂ e₂
  rw [← low_geometric_iff hf ha hsa,← PR.upper_geometric_iff hf hn hc.le,
    ← same_law hf hl,← same_law hf hu,same_profile h₁,same_profile h₂]
  exact ⟨h₃,h₄,eq_comm.trans h₃.eq,h₄.eq⟩

end Planar.BL
