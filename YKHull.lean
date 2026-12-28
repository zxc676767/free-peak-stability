import QCMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- Convex upper envelope of two bodies. -/
def upper (A B : Set (Space n)) := closedConvexHull ℝ (A∪B)

theorem left (A B : Set (Space n)) : A⊆upper A B :=
  subset_union_left.trans subset_closedConvexHull

theorem right (A B : Set (Space n)) : B⊆upper A B :=
  subset_union_right.trans subset_closedConvexHull

theorem solid (ha : PR.Solid A) (hb : PR.Solid B) : PR.Solid (upper A B) := by
  obtain ⟨R,hR⟩ := (ha.compact.union hb.compact).isBounded.subset_closedBall 0
  have hc : IsCompact (upper A B) :=
    (isCompact_closedBall _ R).of_isClosed_subset isClosed_closedConvexHull
      (closedConvexHull_min hR (convex_closedBall _ _) Metric.isClosed_closedBall)
  exact ⟨hc,convex_closedConvexHull,ha.pos.trans_le
    (measureReal_mono (left A B) hc.measure_lt_top.ne)⟩

theorem sup_upper (ha : PR.Solid A) (hb : PR.Solid B) (p : Dual n) :
    supVal (upper A B) p=max (supVal A p) (supVal B p) := by
  have hc := solid ha hb
  obtain ⟨a,ha₀,ha',_⟩ := sup_bound ha p
  obtain ⟨b,hb₀,hb',_⟩ := sup_bound hb p
  obtain ⟨c,hc₀,hc',_⟩ := sup_bound hc p
  refine le_antisymm ?_ (max_le (ha'.trans_le (sup_mem hc (left A B ha₀) p))
    (hb'.trans_le (sup_mem hc (right A B hb₀) p)))
  rw [hc']
  refine closedConvexHull_min ?_
    (convex_halfSpace_le p.toLinearMap.isLinear (max (supVal A p) (supVal B p)))
    (isClosed_le p.continuous continuous_const) hc₀
  rintro z (hz|hz)
  · exact (sup_mem ha hz p).trans (le_max_left _ _)
  exact (sup_mem hb hz p).trans (le_max_right _ _)

theorem near_upper (hk : PR.Solid K) (hs : ∀ j, PR.Solid (S j))
    (hh : ∀ j, PR.Solid (H j)) (hS : Near K S) (hH : Near K H) :
    Near K (fun j => upper (S j) (H j)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) hS,
    Tendsto.eventually_lt_const (half_pos he) hH] with j hj hj'
  have hd (A : Set (Space n)) (ha : PR.Solid A) :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty ha.nonempty
      hk.compact.isBounded ha.compact.isBounded
  have h₁ (A : Set (Space n)) (ha : PR.Solid A) (h : hausdorffDist K A<ε/2) :
      A ⊆ K + closedBall 0 (ε/2) := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := exists_dist_lt_of_hausdorffDist_lt' hz h (hd A ha)
    exact ⟨x,hx,z-x,by rw [mem_closedBall,dist_zero_right,←dist_eq_norm,dist_comm];exact hxz.le,
      add_sub_cancel _ _⟩
  have h₂ : upper (S j) (H j) ⊆ K + closedBall 0 (ε/2) :=
    closedConvexHull_min (union_subset (h₁ _ (hs j) hj) (h₁ _ (hh j) hj'))
      (hk.convex.add (convex_closedBall _ _)) (hk.compact.add (isCompact_closedBall _ _)).isClosed
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_) (half_lt_self he)
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj (hd _ (hs j))
    exact ⟨z,left _ _ hz,hxz.le⟩
  intro x hx
  obtain ⟨z,hz,y,hy,rfl⟩ := h₂ hx
  exact ⟨z,hz,by rw [dist_eq_norm,add_sub_cancel_left,←dist_zero_right];exact hy⟩

end Planar.YK
