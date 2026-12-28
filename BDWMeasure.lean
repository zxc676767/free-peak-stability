import BDWBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem layer {A : ι → Set (Space (n+1))} (hu : IsCompact U)
    (ha : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i⊆U \ W) (hd : Pairwise (Disjoint on A)) :
    ∑ i,volume.real (A i)≤volume.real (U \ W) := by
  have ht : volume (U \ W) ≠ ∞ := measure_ne_top_of_subset (show U \ W ⊆ U from diff_subset) hu.measure_lt_top.ne
  rw [←measureReal_iUnion_fintype hd ha (fun i => measure_ne_top_of_subset (hs i) ht)]
  exact measureReal_mono (iUnion_subset hs) ht

theorem cover {A : ι → Set (Space (n+1))} (ha : ∀ i, IsCompact (A i))
    (hs : U ⊆ ⋃ i,A i) : volume.real U ≤ ∑ i,volume.real (A i) :=
  (measureReal_mono hs (isCompact_iUnion ha).measure_lt_top.ne).trans
    (measureReal_iUnion_fintype_le A)

omit [Fintype ι] in
theorem meet (l : ι → Dual (n+1)) (h a b : ι → ℝ) (ht : 0≤t) :
    body l h a t ∩ body l h b t=body l h (a ⊓ b) t := by
  ext x
  simp only [mem_inter_iff,row,Pi.inf_apply,mul_min_of_nonneg _ _ ht,
    add_min,le_min_iff,forall_and]

def loose (a b : ι → ℝ) (i : ι) : ι → ℝ := fun j => if j=i then b i else a j

omit [Fintype ι] in
theorem single_disjoint (l : ι → Dual (n+1)) (h a b : ι → ℝ) (t : ℝ) :
    Pairwise (Disjoint on fun i => body l h (loose a b i) t \ body l h a t) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hx.2
  intro k
  by_cases hk : k=i
  · simpa only [Pi.add_apply,Pi.smul_apply,loose,if_neg (hk.symm ▸ hij : k≠j)] using hy.1 k
  simpa only [Pi.add_apply,Pi.smul_apply,loose,if_neg hk] using hx.1 k

end Planar.BDW
