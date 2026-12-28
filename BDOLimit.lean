import BDOBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDO
open Dimension NP BCW BDW
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Dual (n+1)} {h m b a : ι → ℝ} {i : ι}
  {K : Set (Space (n+1))} {x : Space (n+1)} {t : ℝ}

theorem compact_cap (hk : IsCompact K) (hf : Facets K l h m)
    (b a : ι → ℝ) (i : ι) (t : ℝ) : IsCompact (cap l h b a i t) := by
  unfold cap
  split
  next h =>
    exact (BDF.cone_compact hk hf h.1 b t).inter_right
      (isClosed_le (l i).continuous continuous_const)
  exact isCompact_empty

theorem cap_limit (hk : IsCompact K) (hf : Facets K l h m)
    (b a : ι → ℝ) (i : ι) :
    Tendsto (fun t : ℝ => volume.real (cap l h b a i t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (gain n h m b a i)) := by
  by_cases hi : h i=0 ∧ b i<0
  · simpa only [cap,if_pos hi,gain,BDS.depth,if_pos hi.1,max_eq_left (neg_nonneg.mpr hi.2.le),
      BDS.fraction,if_pos (And.intro hi.2 hi.1)] using BDF.cut_limit hk hf hi.1 hi.2 a
  have hi' : ¬(b i<0 ∧ h i=0) := fun h => hi h.symm
  simp only [cap,if_neg hi,gain,BDS.fraction,if_neg hi',mul_zero,measureReal_empty,zero_div]
  exact tendsto_const_nhds

theorem limit (hk : IsCompact K) (hf : Facets K l h m) (b a : ι → ℝ) :
    Tendsto (fun t : ℝ => (∑ i, volume.real (cap l h b a i t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i, gain n h m b a i)) := by
  simpa only [Finset.sum_div] using
    tendsto_finset_sum Finset.univ (fun i _ => cap_limit hk hf b a i)

end Planar.BDO
