import BDWInput
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem defect (hk : PR.Solid K) (hf : Facets K l h m) (hp : PR.Solid P)
    (hg : ∀ i,g i=supVal P (l i)) :
    Tendsto (fun t => volume.real (body l h g t \ (K+t • P))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨a,ha,hs⟩ := sandwich hf hp hg
  have hu := subtract (first hk.compact hf g) (first hk.compact hf a) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨compact hk.compact hf _ _,compact hk.compact hf _ _,enlarge ha (show 0<t from ht).le⟩)
  have hl := tendsto_finset_sum Finset.univ fun i _ => side hk.compact hf ha i
  have hh := hu.sub hl
  rw [Finset.sum_sub_distrib,sub_self] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg measureReal_nonneg (show 0<t from ht).le
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  obtain ⟨h₀,hi,ho⟩ := hs t ht
  have hx := hk.compact.add (hp.compact.smul t)
  have hv := compact hk.compact hf a t
  have hw := compact hk.compact hf g t
  have hr := layer (W:=body l h a t) hx (fun i =>
    (compact hk.compact hf (loose a g i) t).measurableSet.diff hv.measurableSet)
    (fun i _ hy => ⟨hi i hy.1,hy.2⟩) (single_disjoint l h a g t)
  rw [measureReal_diff h₀ hv.measurableSet hx.measure_lt_top.ne] at hr
  rw [measureReal_diff ho hx.measurableSet hw.measure_lt_top.ne,
    measureReal_diff (h₀.trans ho) hv.measurableSet hw.measure_lt_top.ne,←Finset.sum_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [hr]) ht.le

end Planar.BDW
