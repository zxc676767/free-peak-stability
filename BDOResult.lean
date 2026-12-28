import BDOCover
import BDOLimit

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDO
open Dimension NP BCW BDW
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Dual (n+1)} {h m b a : ι → ℝ} {i : ι}
  {K : Set (Space (n+1))} {x : Space (n+1)} {t : ℝ}

/-- The extra comparison volume in the input body is bounded above by
the sum of the truncated visible-face volumes. No assumptions on ties or
on nondegeneracy of the vertex are needed. -/
theorem bound (hk : IsCompact K) (hf : Facets K l h m) (hz : 0∈K) (b a : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      volume.real ((trial l h b t ∩ body l h a t) \ body l h b t) ≤
      ∑ i, volume.real (cap l h b a i t) := by
  filter_upwards [cover hf hz b a] with t ht
  have hc := isCompact_iUnion (fun i => compact_cap hk hf b a i t)
  exact (measureReal_mono ht hc.measure_lt_top.ne).trans (measureReal_iUnion_fintype_le _)

end Planar.BDO
