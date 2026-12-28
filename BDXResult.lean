import BDWFirst
import BCPSize
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDX
open Dimension NP BCW BDW HG
variable {n : ℕ} {ι : Type} [Fintype ι] {l : ι → Dual (n+1)} {h m : ι → ℝ}
    {K : Set (Space (n+1))}

/-- Moving every row outwards encloses both the original body and the
convex hull with the origin. Moving every row inwards gives a common core. -/
theorem valid (hk : PR.Solid K) (hf : Facets K l h m) (hz : 0∈K) (b : ι → ℝ) :
    ∃ C V : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), PR.Solid (trial l h b t) ∧ 0∈trial l h b t ∧
      volume.real (trial l h b t) ≤ V ∧ delta K (trial l h b t) ≤ C*t := by
  let a := fun i => -|b i|
  let c := fun i => |b i|
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (body l h c t) ∧
      IsCompact (body l h a t) ∧ body l h a t⊆body l h c t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨BDW.compact hk.compact hf c t,BDW.compact hk.compact hf a t,
      enlarge (fun i => (neg_abs_le (b i)).trans (le_abs_self _)) (show 0<t from ht).le⟩
  have hd := BDW.subtract (BDW.first hk.compact hf c) (BDW.first hk.compact hf a) hi
  have hv : Tendsto (fun t => volume.real (body l h c t))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real K)) := by
    obtain ⟨rfl,⟨p,hp⟩,_⟩ := geometry hf
    exact NN.perturb hk.compact hp c
  let L := (∑ i,m i*c i)-(∑ i,m i*a i)
  refine ⟨L+1,volume.real K+1,?_⟩
  filter_upwards [self_mem_nhdsWithin,BDW.solid hk hf b,hi,
    hd.eventually_lt_const (lt_add_one L),hv.eventually_lt_const (lt_add_one _)]
    with t ht hb hj hD hV
  have ht' : 0<t := ht
  have hW : PR.Solid (trial l h b t) := BCP.fan_solid hb
  have hlo : body l h a t⊆K := by
    intro x hx
    apply (hf.1 x).mpr
    intro i
    exact ((row _ _ _ _ _).mp hx i).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht'.le (neg_nonpos.mpr (abs_nonneg _))))
  have hhi : K⊆body l h c t := by
    intro x hx
    exact (row _ _ _ _ _).mpr fun i => ((hf.1 x).mp hx i).trans
      (le_add_of_nonneg_right (mul_nonneg ht'.le (abs_nonneg _)))
  have hlo' : body l h a t⊆trial l h b t :=
    (enlarge (fun i => neg_abs_le (b i)) ht'.le).trans (base _)
  have hhi' : trial l h b t⊆body l h c t :=
    convexHull_min (insert_subset (hhi hz) (enlarge (fun i => le_abs_self (b i)) ht'.le))
      (NI.convex _ _)
  refine ⟨hW,tip _,(measureReal_mono hhi' hj.1.measure_lt_top.ne).trans hV.le,?_⟩
  refine le_trans ?_ ((div_lt_iff₀ ht').mp hD).le
  rw [delta,←measureReal_symmDiff_eq hk.compact.measurableSet hW.compact.measurableSet
    hk.compact.measure_lt_top.ne hW.compact.measure_lt_top.ne]
  apply measureReal_mono _ (measure_ne_top_of_subset diff_subset hj.1.measure_lt_top.ne)
  rintro x (hx|hx)
  · exact ⟨hhi hx.1,fun h => hx.2 (hlo' h)⟩
  exact ⟨hhi' hx.1,fun h => hx.2 (hlo h)⟩

end Planar.BDX
