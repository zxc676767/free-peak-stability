import QCMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- Adding a marked point to a convex body. -/
def adjoin (A : Set (Space n)) (x : Space n) := closedConvexHull ℝ (A∪{x})

theorem left (A : Set (Space n)) (x : Space n) : A⊆adjoin A x :=
  subset_union_left.trans subset_closedConvexHull

theorem right (A : Set (Space n)) (x : Space n) : x∈adjoin A x :=
  subset_closedConvexHull (show x ∈ A ∪ {x} from Or.inr rfl)

theorem solid (ha : PR.Solid A) (x : Space n) : PR.Solid (adjoin A x) := by
  obtain ⟨R,hR⟩ := (ha.compact.union (isCompact_singleton (x := x))).isBounded.subset_closedBall 0
  have hc : IsCompact (adjoin A x) :=
    (isCompact_closedBall _ R).of_isClosed_subset isClosed_closedConvexHull
      (closedConvexHull_min hR (convex_closedBall _ _) Metric.isClosed_closedBall)
  exact ⟨hc,convex_closedConvexHull,ha.pos.trans_le
    (measureReal_mono (left A x) hc.measure_lt_top.ne)⟩

theorem sup_upper (ha : PR.Solid A) (x : Space n) (p : Dual n) :
    supVal (adjoin A x) p=max (supVal A p) (p x) := by
  have hc := solid ha x
  obtain ⟨a,ha₀,ha',_⟩ := sup_bound ha p
  obtain ⟨c,hc₀,hc',_⟩ := sup_bound hc p
  refine le_antisymm ?_ (max_le (ha'.trans_le (sup_mem hc (left A x ha₀) p))
    (sup_mem hc (right A x) p))
  rw [hc']
  refine closedConvexHull_min ?_
    (convex_halfSpace_le p.toLinearMap.isLinear (max (supVal A p) (p x)))
    (isClosed_le p.continuous continuous_const) hc₀
  rintro z (hz|hz)
  · exact (sup_mem ha hz p).trans (le_max_left _ _)
  rw [Set.mem_singleton_iff] at hz
  subst z
  exact le_max_right (supVal A p) (p x)

theorem near_upper (hk : PR.Solid K) (hs : ∀ j, PR.Solid (S j))
    (hx : x∈K) (hS : Near K S) (hZ : Tendsto Z atTop (𝓝 x)) :
    Near K (fun j => adjoin (S j) (Z j)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) hS,
    Metric.tendsto_nhds.mp hZ _ (half_pos he)] with j hj hj'
  have hd (A : Set (Space n)) (ha : PR.Solid A) :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty ha.nonempty
      hk.compact.isBounded ha.compact.isBounded
  have h₁ (A : Set (Space n)) (ha : PR.Solid A) (h : hausdorffDist K A<ε/2) :
      A ⊆ K + closedBall 0 (ε/2) := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := exists_dist_lt_of_hausdorffDist_lt' hz h (hd A ha)
    exact ⟨x,hx,z-x,by rw [mem_closedBall,dist_zero_right,←dist_eq_norm,dist_comm];exact hxz.le,
      add_sub_cancel _ _⟩
  have hZ' : {Z j} ⊆ K + closedBall 0 (ε/2) := by
    refine Set.singleton_subset_iff.mpr ⟨x,hx,Z j-x,?_,add_sub_cancel _ _⟩
    rw [mem_closedBall,dist_zero_right,←dist_eq_norm]
    exact hj'.le
  have h₂ : adjoin (S j) (Z j) ⊆ K + closedBall 0 (ε/2) :=
    closedConvexHull_min (union_subset (h₁ _ (hs j) hj) hZ')
      (hk.convex.add (convex_closedBall _ _)) (hk.compact.add (isCompact_closedBall _ _)).isClosed
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_) (half_lt_self he)
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj (hd _ (hs j))
    exact ⟨z,left _ _ hz,hxz.le⟩
  intro x hx
  obtain ⟨z,hz,y,hy,rfl⟩ := h₂ hx
  exact ⟨z,hz,by rw [dist_eq_norm,add_sub_cancel_left,←dist_zero_right];exact hy⟩

end Planar.IAC

