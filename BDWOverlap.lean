import BDWExcess
import BDWFirst
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem overlap (hk : PR.Solid K) (hf : Facets K l h m) (hz : 0∈K) (b a : ι → ℝ) :
    Tendsto (fun t => (volume.real (trial l h b t ∩ body l h a t)-volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i,(m i*min (b i) (a i)+BDO.gain n h m b a i))) := by
  have ht := (first hk.compact hf (b ⊓ a)).add (excess hk hf hz b a)
  rw [← Finset.sum_add_distrib] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,tight hk hf b] with t hp hc
  have hh : (trial l h b t ∩ body l h a t) ∩ body l h b t=body l h (b ⊓ a) t := by
    rw [←meet l h b a (show 0<t from hp).le]
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨base _ h.1,h.2⟩,h.1⟩⟩
  have he := measureReal_diff_add_inter (μ:=volume) (compact hk.compact hf b t).measurableSet
    (hc.inter (compact hk.compact hf a t)).measure_lt_top.ne
  rw [hh] at he
  rw [←add_div,←he]
  ring

theorem fan_first (hk : PR.Solid K) (hf : Facets K l h m) (hz : 0∈K) (b : ι → ℝ) :
    Tendsto (fun t => (volume.real (trial l h b t)-volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i,(m i*b i + m i*BDS.depth (h i) (b i)/((n+1:ℕ):ℝ)))) := by
  let a := fun i => max (b i) 0
  have hh (i) : min (b i) (a i)=b i := min_eq_left (le_max_left ..)
  have he (i) : BDO.gain n h m b a i=m i*BDS.depth (h i) (b i)/((n+1:ℕ):ℝ) := by
    by_cases hi : h i=0
    · rcases lt_or_ge (b i) 0 with h'|h'
      · simp [BDO.gain,a,max_eq_right h'.le,BDS.fraction,hi,h']
      simp [BDO.gain,BDS.depth,hi,max_eq_right (neg_nonpos.mpr h')]
    simp [BDO.gain,BDS.depth,hi]
  have ht := overlap hk hf hz b a
  simp_rw [hh,he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0≤t := (show 0<t from ht).le
  have hs : trial l h b t⊆body l h a t := convexHull_min (insert_subset
    (NI.zero_mem (fun i => add_nonneg (heights hf hz i)
      (mul_nonneg hp (le_max_right (b i) 0))))
    (enlarge (fun i => le_max_left (b i) 0) hp)) (NI.convex ..)
  rw [inter_eq_self_of_subset_left hs]

end Planar.BDW
