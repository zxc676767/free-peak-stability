import BDWPack
import BDWAmount
import BDOResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem tight (hk : PR.Solid K) (hf : Facets K l h m) (b : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (trial l h b t) := by
  filter_upwards [solid hk hf b] with t ht
  exact fan_compact ht.compact ht.convex ht.nonempty

theorem excess (hk : PR.Solid K) (hf : Facets K l h m) (hz : 0∈K) (b a : ι → ℝ) :
    Tendsto (fun t => volume.real ((trial l h b t ∩ body l h a t) \ body l h b t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i,BDO.gain n h m b a i)) := by
  rw [tendsto_order]
  constructor
  · intro z hz'
    have hh := tendsto_finset_sum Finset.univ fun i _ =>
      ((amount_cont n h m b a i).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    simp only [amount_zero] at hh
    obtain ⟨δ,hδ,hu,hl⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ from self_mem_nhdsWithin).and
      ((hh.eventually_const_lt hz').and (eventually_all.mpr
        (narrow_limit hk.compact hf b a)))).exists
    have lim := tendsto_finset_sum Finset.univ fun i _ => hl i
    filter_upwards [lim.eventually_const_lt hu,self_mem_nhdsWithin,tight hk hf b] with t ht ht' hc
    rw [←Finset.sum_div] at ht
    exact ht.trans_le (div_le_div_of_nonneg_right (packing hk.compact hf hz ht' hδ hc a)
      (show 0<t from ht').le)
  intro z hz'
  filter_upwards [(BDO.limit hk.compact hf b a).eventually_lt_const hz',
    BDO.bound hk.compact hf hz b a,self_mem_nhdsWithin] with t ht hu ht'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hu (show 0<t from ht').le) ht

end Planar.BDW
