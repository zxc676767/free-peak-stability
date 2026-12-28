import PRSolid
import Mathlib.Topology.MetricSpace.Closeds

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.MD
open Dimension

variable {n : ℕ} {R : ℝ} {A K S : Set (Space n)}
    {C : ℕ → Set (Space n)}

/-- Hausdorff selection in any compact ambient set. Using the subtype of
the containing set retains the outer bound for the limit. -/
theorem select (hA : IsCompact A) (hc : ∀ j, PR.Solid (C j))
    (hb : ∀ j, C j ⊆ A) :
    ∃ (q : ℕ → ℕ) (K : Set (Space n)), StrictMono q ∧
      IsCompact K ∧ K.Nonempty ∧ K ⊆ A ∧
      Tendsto (fun j => hausdorffDist K (C (q j))) atTop (𝓝 0) := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let G := fun i : ℕ => (Subtype.val : A → Space n) ⁻¹' C i
  have hg (i) : IsCompact (G i) := ((hc i).compact.isClosed.preimage continuous_subtype_val).isCompact
  have hgn (i) : (G i).Nonempty := by
    obtain ⟨x,hx⟩ := (hc i).nonempty
    exact ⟨⟨x,hb i hx⟩,hx⟩
  let F := fun i => (⟨⟨G i,hg i⟩,hgn i⟩ : NonemptyCompacts A)
  obtain ⟨Q,_,q,hq,ht⟩ := isCompact_univ.tendsto_subseq (x:=F) (fun _ => mem_univ _)
  refine ⟨q,Subtype.val '' (Q : Set A),hq,Q.isCompact.image continuous_subtype_val,
    Q.nonempty.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hh := (tendsto_const_nhds (x:=Q)).dist ht
  rw [dist_self] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have he : Subtype.val '' G (q i)=C (q i) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    intro hx
    exact ⟨⟨x,hb _ hx⟩,hx,rfl⟩
  change hausdorffDist (Q : Set A) (G (q i))=hausdorffDist (Subtype.val '' (Q : Set A)) (C (q i))
  rw [←he,hausdorffDist_image isometry_subtype_coe]

/-- Convexity passes to the Hausdorff limit, even when the approximating
bodies have no common point. -/
theorem convex_limit (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ∀ j, PR.Solid (C j))
    (ht : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0)) :
    Convex ℝ K := by
  have hf (i) := hausdorffEdist_ne_top_of_nonempty_of_bounded hn
    (hc i).nonempty hk.isBounded (hc i).compact.isBounded
  intro x hx y hy a b ha hb hab
  rw [← hk.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i,hi⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨p,hp,hp'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hi (hf i)
  obtain ⟨q,hq,hq'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hi (hf i)
  obtain ⟨z,hz,hz'⟩ := exists_dist_lt_of_hausdorffDist_lt'
    ((hc i).convex hp hq ha hb hab) hi (hf i)
  have hl : dist (a • x + b • y) (a • p + b • q) < ε/2 := by
    refine lt_of_le_of_lt (dist_add_add_le _ _ _ _) ?_
    rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    rcases eq_or_lt_of_le ha with h|h
    · rw [← h,zero_add] at hab
      simpa only [←h,hab,one_mul,zero_mul,zero_add] using hq'
    linarith only [mul_lt_mul_of_pos_left hp' h,mul_le_mul_of_nonneg_left hq'.le hb,
      congrArg (fun u => u*ε) hab]
  exact ⟨z,hz,lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add hl (by rwa [dist_comm] : dist (a • p + b • q) z < ε/2)).trans_eq
      (add_halves _))⟩

end Planar.MD
